-- Prove2me | solution 1 for ssc_d1_streamed_sample
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:55.50183+00:00
-- url     : https://prove2.me/submissions/e894f1b5-43cc-47a1-a189-1033bbf15605

import Definitions.hex_32.hex_33.Def_SscSampleStream
import Theorems.hex_3f.hex_f6.Thm_ssc_d1_ordered_mode_sum
import Theorems.hex_18.hex_5b.Thm_ssc_d1_enumerate_modes
import Theorems.hex_ed.hex_3a.Thm_ssc_d1_stream_modes
import Theorems.hex_10.hex_47.Thm_ssc_d1_block_fold
import Theorems.hex_21.hex_58.Thm_ssc_d1_tower_decoder_injective
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points

open Ssc Ssc.D1

private theorem foldRelation {A B K : Type} (rel : A → B → Prop) (f : A → K → A) (g : B → K → B) (ls : List K)
    (step : ∀i∈ls,∀a b,rel a b → rel (f a i) (g b i)) (a b) (init : rel a b) :
    rel (ls.foldl f a) (ls.foldl g b) := by
  induction ls generalizing a b with
  | nil => exact init
  | cons i rest ih =>
    exact ih (fun j h=>step j (List.mem_cons_of_mem _ h)) _ _ (step i List.mem_cons_self _ _ init)

private theorem productLeft {A K : Type} [CommMonoid A] (items : List K) (f : K → A) (a : A) :
    items.foldl (fun x i=>x*f i) a=a*(items.map f).prod := by
  induction items generalizing a with
  | nil => simp
  | cons i tail ih => simp only [List.foldl_cons,ih,List.map_cons,List.prod_cons,mul_assoc]

theorem solution {H n a d k p : ℕ} {f : Polynomial ℤ} (mon : f.Monic) (dim : f.natDegree=d+1)
    (sound : TowerFunction.Sound) (w : Fin (d+1) → Bool)
    (coef : ∀j : Fin (d+1),(RingCode.bitVector (p:=p+1) w).get j=(f.coeff j.val:ZMod (2^(p+1))))
    (L : TileLayout (Fin H×Labels a 64) n a 64)
    (child : Fin 64 → ModeCode (L.counts (p+1)) (p+1) → SampleBlock d k (p+1)) :
    let v := p+1
    let enc := (TapeCodec.block d k v).write
    let low := RingCode.bitVector (p:=v) w
    let order := GlobalModeTape.order (p':=v) L
    let count := (GlobalModeTape.labels (p':=v) L).size
    SampleStream.value (List.ofFn w) v (k+1) count (fun xs g=>enc (child g (readModeWord v order xs)))=
      enc (L.foldBlocks (RingCode.tower (t:=k) v low) (RingCode.towerScalar low 1) (RingCode.towerScalar low 2) v child) := by
  classical
  let v := p+1
  let enc := (TapeCodec.block d k v).write
  let low := RingCode.bitVector (p:=v) w
  let ops := RingCode.tower (t:=k) v low
  let scalar := RingCode.towerScalar (t:=k) low
  let read := RingCode.decodeTower (d:=d) (t:=k) f v
  let R := modularTower f (k+1) v
  let β := readModeWord v (GlobalModeTape.order (p':=v) L)
  let count := (GlobalModeTape.labels (p':=v) L).size
  let ts := GlobalModeTape.tiers count v
  let W := List.ofFn w
  let cost := fun c : ModeCode (L.counts v) v=>codeWeight (fun g h z=>L.tier g h z+1) c
  let term := fun c : ModeCode (L.counts v) v=>(2:R)^cost c*∏g,read (child g c)
  let relation := fun (raw : List Bool) (y : R)=>∃ x : SampleBlock d k v,raw=enc x ∧ read x=y
  have ok : ops.Correct read := (ssc_d1_tower_array mon d k v dim (Nat.succ_pos _) low coef).1
  have embed := (ssc_d1_block_points f d k v low).1
  have scalarRel (z : ℤ) : relation (CrossingMachine.embedded W v (k+1) z) (z:R) := by
    refine ⟨scalar (z:ZMod (2^v)),GridSample.scalar w _,?_⟩
    exact (embed _).trans (map_intCast _ _)
  have mulRel (x y : List Bool) (a b : R) (hx : relation x a) (hy : relation y b) :
      relation (SampleStream.multiply W v (k+1) x y) (a*b) := by
    obtain ⟨u,rfl,rfl⟩ := hx
    obtain ⟨b,rfl,rfl⟩ := hy
    exact ⟨ops.mul u b,TowerFunction.applied sound .mul d k p w u b,ok.2.2.2 _ _⟩
  have addRel (x y : List Bool) (a b : R) (hx : relation x a) (hy : relation y b) :
      relation (SampleStream.add W v (k+1) x y) (a+b) := by
    obtain ⟨u,rfl,rfl⟩ := hx
    obtain ⟨b,rfl,rfl⟩ := hy
    exact ⟨ops.add u b,TowerFunction.applied sound .add d k p w u b,ok.2.1 _ _⟩
  have full (xs : List ℕ) (hx : xs∈exponentLists ts (v-1)) :
      relation (SampleStream.term W v (k+1) xs (fun g=>enc (child g (β xs)))) (term (β xs)) := by
    obtain ⟨len,afford⟩ := ((ssc_d1_enumerate_modes ts (v-1)).1 xs).mp hx
    have len' : xs.length=count := by simpa [ts,GlobalModeTape.tiers] using len
    have sm : ∀x∈xs,x<v+1 := by intro x mem; have := StreamWeight.small len x mem; omega
    have price : GlobalModeTape.sumCost (ModeCursorTape.nums xs) xs.length v=cost (β xs) := by
      change _=cost (readModeWord v (GlobalModeTape.order (p':=v) L) xs)
      exact (StreamWeight.weight (p:=v) L xs len' sm).trans (congrArg cost (GlobalModeTape.modeWord (p':=v) L xs).symm)
    have initial : relation (SampleStream.seed W v (k+1) (ModeCursorTape.nums xs) xs.length) ((2:R)^cost (β xs)) := by
      unfold SampleStream.seed; rw [price]; simpa only [Int.cast_pow,Int.cast_ofNat] using scalarRel ((2:ℤ)^cost (β xs))
    have match_ := foldRelation relation (fun acc g=>SampleStream.multiply W v (k+1) acc (enc (child g (β xs))))
      (fun acc g=>acc*read (child g (β xs))) (List.finRange 64)
      (fun g _ x y h=>mulRel _ _ _ _ h ⟨_,rfl,rfl⟩) _ _ initial
    rw [productLeft,←Fin.prod_univ_def] at match_
    exact match_
  have start : relation (SampleStream.zero W v (k+1)) 0 := by
    simpa only [SampleStream.zero,Int.cast_zero] using scalarRel 0
  have accumulated := foldRelation relation _ (fun r xs=>r+term (β xs)) (exponentLists ts (v-1))
    (fun xs mem x y h=>addRel _ _ _ _ h (full xs mem)) _ _ start
  let answer := L.foldBlocks ops (scalar 1) (scalar 2) v child
  have exactAnswer : read answer=L.foldChildren v (fun g c=>read (child g c)) :=
    ssc_d1_block_fold L ops read ok _ _ ((embed 1).trans (map_one _)) ((embed 2).trans (map_ofNat _ 2)) v child
  have eqSum : (exponentLists ts (v-1)).foldl (fun r xs=>r+term (β xs)) 0=read answer := by
    rw [exactAnswer]
    have natural := ssc_d1_ordered_mode_sum (fun g h z=>L.tier g h z) (L.order v) (Nat.succ_pos p) term
    have physical := ssc_d1_ordered_mode_sum (fun g h z=>L.tier g h z) (GlobalModeTape.order (p':=v) L) (Nat.succ_pos p) term
    let emit := fun (b : R) xs=>b+term (β xs)
    have mapOrder := congrArg (fun tiers=>visitExponents emit tiers (v-1) [] 0) (GlobalModeTape.tiersCorrect (p':=v) L)
    have visit := ssc_d1_stream_modes emit ts (v-1) [] 0
    simpa only [TileLayout.foldChildren,emit,term,cost,List.reverse_nil,List.nil_append] using visit.symm.trans (mapOrder.trans (physical.trans natural.symm))
  obtain ⟨result,bytes,correct⟩ := accumulated
  have same := ssc_d1_tower_decoder_injective mon p d k dim (correct.trans eqSum)
  exact bytes.trans (congrArg enc same)
