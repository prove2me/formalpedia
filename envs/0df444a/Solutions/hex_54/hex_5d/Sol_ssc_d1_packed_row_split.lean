-- Prove2me | solution 1 for ssc_d1_packed_row_split
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:42.863806+00:00
-- url     : https://prove2.me/submissions/9156717f-6537-4ea4-9e6b-62a95b4c24c0

import Theorems.hex_04.hex_54.Thm_ssc_d1_packed_tile_form
import Theorems.hex_ef.hex_79.Thm_ssc_d1_slot_tile_groups
import Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port

theorem solution {R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ}
    (hom : Ssc.D1.dyadicIntegers →+* R) (place : Fin n → K × Fin (2^a)) (inj : Function.Injective place)
    (symbols : K → Fin r × Fin r) (shift : Ssc.D1.Grid a) (nonzero : shift≠0)
    (i : Fin a) (level : Ssc.D1.gridLevel shift=i.val) (p : ℕ) (z : R) (zero : (2:R)^(p+1)=0) (e : Fin n) :
    let W := Ssc.D1.portWeight hom place shift z e
    let groups := Ssc.D1.tileGroups (i:=i.val) symbols
    let dest := (groups (Ssc.D1.tileAt place i.val e)).1
    ∃ Q : Ssc.D1.Tile K i.val → ℕ → R,
      (∀ t, (place e).1≠t.1 ∨ dest≠(groups t).1 ∨ dest=(groups t).2 → ∀ b, Q t b=0) ∧
      ∀ X : Fin n → R, ∑ j, W j*X j =
        (∑ j, if dest=(groups (Ssc.D1.tileAt place i.val j)).2 then W j*X j else 0) +
          ∑ t, (Finset.range p).sum (fun b => Q t b*((2:R)^(b+1)*Ssc.D1.tileMoment place i.val t b X)) := by
  classical
  let W := Ssc.D1.portWeight hom place shift z e
  let addr := Ssc.D1.tileAt place i.val
  let groups := Ssc.D1.tileGroups (i:=i.val) symbols
  let dest := (groups (addr e)).1
  let edges := Ssc.D1.tileEdges place i.val
  dsimp only
  have step (t : Ssc.D1.Tile K i.val) : ∃ q : ℕ → R,
      (((place e).1≠t.1 ∨ dest≠(groups t).1 ∨ dest=(groups t).2) → ∀ b, q b=0) ∧
      ∀ X : Fin n → R, (edges t).sum (fun j => W j*X j) =
        (edges t).sum (fun j => if dest=(groups t).2 then W j*X j else 0) +
          (Finset.range p).sum (fun b => q b*((2:R)^(b+1)*Ssc.D1.tileMoment place i.val t b X)) := by
    by_cases localTerm : dest=(groups t).2
    · exact ⟨fun _ => 0,fun _ _ => rfl,fun X => by simp [localTerm]⟩
    by_cases key : (place e).1=t.1
    · obtain ⟨sameBit,sameDest⟩ := (ssc_d1_slot_tile_groups place symbols i e).2.2 t key localTerm
      let E := ((edges t).orderIsoOfFin rfl).toEquiv
      let col := fun c : Fin (edges t).card => (E c).val
      have atTile (c) : addr (col c)=t := (Finset.mem_filter.mp (E c).property).2
      have samePacket (c) : (place e).1=(place (col c)).1 := key.trans (congrArg Prod.fst (atTile c)).symm
      have offset (c) : (place (col c)).2.val%2^(Ssc.D1.gridLevel shift+1)=t.2.val := by
        rw [level]
        exact congrArg (fun v : Ssc.D1.Tile K i.val => v.2.val) (atTile c)
      have bit : (place e).2.val.testBit (Ssc.D1.gridLevel shift)=t.2.val.testBit (Ssc.D1.gridLevel shift) := by rwa [level]
      obtain ⟨q,formula⟩ := ssc_d1_packed_tile_form hom place inj shift nonzero p z zero e col samePacket t.2.val offset bit
      refine ⟨q,?_,?_⟩
      · intro h
        exact False.elim (h.elim (fun h => h key) (fun h => h.elim (fun h => h sameDest) localTerm))
      · intro X
        have enum (f : Fin n → R) : ∑ c, f (col c) = (edges t).sum f :=
          (Fintype.sum_equiv E _ _ (fun _ => rfl)).trans (Finset.sum_coe_sort _ f)
        have h := formula (fun c => X (col c))
        rw [level] at h
        simp only [localTerm,if_false,Finset.sum_const_zero,zero_add]
        calc
          _ = ∑ c, W (col c)*X (col c) := (enum (fun j => W j*X j)).symm
          _ = _ := h.trans (Finset.sum_congr rfl (fun b _ => by rw [show Ssc.D1.tileMoment place i.val t b X =
                ∑ c, (((place (col c)).2.val/2^(i.val+1):ℕ):R)^b*X (col c) from
                  (enum (fun j => (((place j).2.val/2^(i.val+1):ℕ):R)^b*X j)).symm]))
    · refine ⟨fun _ => 0,fun _ _ => rfl,?_⟩
      intro X
      simp only [localTerm,if_false,Finset.sum_const_zero,zero_mul,add_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hit : addr j=t := (Finset.mem_filter.mp hj).2
      have diff : (place e).1≠(place j).1 := fun h => key (h.trans (congrArg Prod.fst hit))
      exact mul_eq_zero_of_left (ssc_d1_zero_port hom place shift z e j diff) _
  choose Q support property using step
  refine ⟨Q,support,?_⟩
  intro X
  have partition (f : Fin n → R) : ∑ t, (edges t).sum f = ∑ j, f j :=
    Finset.sum_fiberwise Finset.univ addr f
  rw [←partition (fun j => W j*X j),←partition (fun j => if dest=(groups (addr j)).2 then W j*X j else 0),
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [property t X]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show addr j=t from (Finset.mem_filter.mp hj).2]
