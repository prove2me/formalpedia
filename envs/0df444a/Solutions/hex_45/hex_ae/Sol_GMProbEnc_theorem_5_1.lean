-- Prove2me | solution 1 for GMProbEnc.theorem_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:29:46.099494+00:00
-- url     : https://prove2.me/submissions/8bdc8587-fd0d-410a-8a07-3d383f43dc4f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2f.hex_00.Thm_GMProbEnc_balanced_coordinate_security
import Theorems.hex_5f.hex_57.Thm_GMProbEnc_remark_3_1
import Mathlib
import Definitions.hex_22.hex_23.Def_GMProbEnc_Security

set_option autoImplicit false

open Polynomial
open GMProbEnc PPADSIS.SubexpSIS Finset
noncomputable section
namespace Switch
open Classical
abbrev Str := List Bool
variable {l n : ℕ}

lemma decode (i d : Str) : decStr (encPair i d) = (i,d) := by
  induction i with
  | nil => rfl
  | cons b i ih =>
    change decStr (true :: b :: encPair i d) = _
    rw [decStr,ih]

open MeasureTheory in
lemma keyBound (F : PredFamily) (σ : Str → Str) (A : PKC) (ha : A.IsPPKC F σ)
    (k : ℕ) (hk : k ∈ F.idx) (hne : (F.S k).Nonempty)
    (p : Str → Prop) (δ : ℝ) (hb : (((F.S k).filter p).card : ℝ) ≤ δ * (F.S k).card) :
    prob (A.keyLaw k) p ≤ δ := by
  let : MeasurableSpace Str := ⊤
  let μ := A.gen.law k
  let E : Set Str := {z | p (decStr z).1}
  let S := (F.S k).filter (fun i => ¬ p i)
  let f := fun i => encPair i (σ i)
  have hf : Function.Injective f := by
    intro i j h
    simpa [f,decode] using congrArg (fun s => (decStr s).1) h
  have hs : (↑(S.image f) : Set Str) ⊆ Eᶜ := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    simpa [f,E,decode] using (mem_filter.mp hi).2
  have hm : ∀ s : Set Str, MeasurableSet s := fun _ => trivial
  have h : μ.toMeasure.real ↑(S.image f) ≤ μ.toMeasure.real Eᶜ := measureReal_mono hs
  rw [probReal_compl_eq_one_sub (hm E),measureReal_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hm _),PMF.toOuterMeasure_apply_finset,
    sum_image hf.injOn,ENNReal.toReal_sum (fun i _ => μ.apply_ne_top _)] at h
  have hw (i : Str) (hi : i ∈ S) : (μ (f i)).toReal = ((F.S k).card : ℝ)⁻¹ := by
    unfold μ f
    rw [ha.1 k hk i (mem_filter.mp hi).1]
    simp
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
  have hn : 0 < ((F.S k).card : ℝ) := by exact_mod_cast hne.card_pos
  have hc : (((F.S k).filter p).card : ℝ) + S.card = (F.S k).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := F.S k) p
  have hp : prob (A.keyLaw k) p = μ.toMeasure.real E := by
    rw [prob,PKC.keyLaw,PKC.pairLaw,PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_map_apply,measureReal_def,PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hm E)]
    rfl
  rw [hp]
  apply le_of_mul_le_mul_right _ hn
  linarith [(div_le_iff₀ hn).mp h]

lemma nonempty (F : PredFamily) (hf : F.IsUnapproximable) :
    EventuallyIn F.idx fun k => (F.S k).Nonempty := by
  have h1 : PosPoly 1 := fun k => by simp
  obtain ⟨K,h⟩ := hf 1 1 h1 h1 1
  refine ⟨K+1,?_⟩
  intro k hk hl
  by_contra he
  have hz := not_nonempty_iff_eq_empty.mp he
  let C : Circuit (k+k) 1 := ⟨[],fun _ => 0,by simp,by intro; simp; omega⟩
  have hc := h k hk (by omega) C (by simp [AtLeastFraction,hz])
  simp [Circuit.size,C] at hc

def ix (j : ℕ) (t : Fin l) : Fin (l+l) :=
  if t.val < j then Fin.natAdd l t else Fin.castLE (by omega) t

def context (C : Circuit n (l+l)) (j : ℕ) : Circuit n l :=
  ⟨C.gates,fun t => C.out (ix j t),C.wf_gates,fun t => C.wf_out (ix j t)⟩

def msg (C : Circuit n (l+l)) (i : Str) (j : ℕ) : Str :=
  (context C j).evalStr (encStr i)

def fixBit (W : Circuit n l) (i : Str) (j : Fin l) (b : Bool) : Str :=
  List.ofFn fun t => if t = j then b else W.eval (wires n (encStr i)) t

lemma endpoints (C : Circuit n (l+l)) (i : Str) :
    (C.evalStr (encStr i)).take l = msg C i 0 ∧ (C.evalStr (encStr i)).drop l = msg C i l := by
  have h : C.evalStr (encStr i) = msg C i 0 ++ msg C i l := by
    unfold Circuit.evalStr
    rw [List.ofFn_add]
    congr 1
    unfold msg Circuit.evalStr
    apply congrArg List.ofFn
    funext t
    simp [Circuit.eval,context,ix]
  have hz : (msg C i 0).length = l := by simp [msg,Circuit.evalStr]
  rw [h]
  exact ⟨by simpa only [hz] using List.take_left (l₁ := msg C i 0) (l₂ := msg C i l),
    by simpa only [hz] using List.drop_left (l₁ := msg C i 0) (l₂ := msg C i l)⟩

lemma step (C : Circuit n (l+l)) (i : Str) (j : Fin l) (p : Str → ℝ) :
    |p (msg C i j) - p (msg C i (j.val+1))| ≤
      |p (fixBit (context C j) i j false) - p (fixBit (context C j) i j true)| := by
  let x := wires n (encStr i)
  let a := (context C j).eval x j
  let b := (context C (j.val+1)).eval x j
  have h0 : msg C i j = fixBit (context C j) i j a := by
    unfold msg Circuit.evalStr fixBit
    apply congrArg List.ofFn
    funext t
    split
    next h => subst t; rfl
    rfl
  have h1 : msg C i (j.val+1) = fixBit (context C j) i j b := by
    unfold msg Circuit.evalStr fixBit
    apply congrArg List.ofFn
    funext t
    split
    next h => subst t; rfl
    next h =>
      have hi : t.val < j.val + 1 ↔ t.val < j.val := by omega
      simp only [Circuit.eval,context,ix,hi]
  rw [h0,h1]
  cases a <;> cases b <;> simp [abs_sub_comm]

lemma chain (C : Circuit n (l+l)) (i : Str) (p : Str → ℝ) (ε : ℝ)
    (h : ∀ j : Fin l, |p (fixBit (context C j) i j false) -
        p (fixBit (context C j) i j true)| ≤ ε) :
    |p ((C.evalStr (encStr i)).take l) - p ((C.evalStr (encStr i)).drop l)| ≤ l * ε := by
  rw [(endpoints C i).1,(endpoints C i).2,
    ← sum_range_sub' (fun j => p (msg C i j)) l]
  apply (abs_sum_le_sum_abs _ _).trans
  trans ∑ _j ∈ range l, ε
  · exact sum_le_sum fun j hj => (step C i ⟨j,mem_range.mp hj⟩ p).trans (h _)
  simp

lemma cover (s : Finset Str) (good event : Str → Prop) (bad : Fin l → Str → Prop) (δ : ℝ)
    (hgood : (1-δ)*s.card ≤ ((s.filter good).card : ℝ))
    (hbad : ∀ j, ((s.filter (fun i => good i ∧ bad j i)).card : ℝ) ≤ δ * s.card)
    (hcover : ∀ i, event i → ∃ j, bad j i) :
    ((s.filter event).card : ℝ) ≤ ((l:ℝ)+1)*δ*s.card := by
  let X := s.filter (fun i => ¬good i)
  let Y := fun j => s.filter (fun i => good i ∧ bad j i)
  have hx : (X.card : ℝ) ≤ δ*s.card := by
    have he : ((s.filter good).card : ℝ) + X.card = s.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := s) good
    linarith
  have hc : s.filter event ⊆ X ∪ univ.biUnion Y := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    by_cases hg : good i
    · obtain ⟨j,hj⟩ := hcover i he
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hi,hg,hj⟩⟩))
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,hg⟩))
  have hh := (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s := univ) (t := Y)) X.card))
  have hcast : ((s.filter event).card : ℝ) ≤ X.card + ∑ j, ((Y j).card : ℝ) := by
    exact_mod_cast hh
  have hs : (∑ j, ((Y j).card : ℝ)) ≤ ∑ _ : Fin l, δ*s.card :=
    sum_le_sum fun j _ => hbad j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith

lemma enlarge (P L : ℕ[X]) (hp : PosPoly P) :
    PosPoly ((L+1)*P) ∧ ∀ k : ℕ, (((L.eval k : ℕ) : ℝ)+1) * recip ((L+1)*P) k = recip P k := by
  constructor
  · intro k
    simp only [eval_mul,eval_add,eval_one]
    exact Nat.mul_pos (by omega) (hp k)
  intro k
  simp only [recip,eval_mul,eval_add,eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have := hp k
  field_simp
end Switch

open Switch
theorem solution (F : PredFamily) (σ : List Bool → List Bool) (hF : F.IsUTPWith σ)
    (Pk : MsgGen → PKC)
    (hPk : ∀ MG : MsgGen, MG.IsMG → (Pk MG).IsPKCFor F.idx MG ∧ (Pk MG).IsPPKC F σ) :
    PolySecure F.idx Pk := by
  classical
  intro M hm Q P₁ P₂ h₁ h₂ T ht R
  let A := Pk M
  let L := M.len
  let U := (L+1)*P₁
  let V := (L+1)*P₂
  have ha := (hPk M hm).2
  obtain ⟨hu,eu⟩ := enlarge P₁ L h₁
  obtain ⟨hv,ev⟩ := enlarge P₂ L h₂
  obtain ⟨K₀,h₀⟩ := Switch.nonempty F hF.2.1
  obtain ⟨K₁,hb⟩ := remark_3_1 F hF.2.1 U 4 hu (by intro k; simp)
  obtain ⟨K₂,hs⟩ := balanced_coordinate_security F σ hF A ha L Q R U V hu hv
  refine ⟨max K₀ (max K₁ K₂),?_⟩
  intro k hk hK W hw
  by_contra! hsmall
  let l := L.eval k
  let C := W.2
  let good := fun i => ∀ b : Bool, ((F.Ωv i b).card : ℝ) > (1/4) * ((F.Ω i).card : ℝ)
  let bad := fun (j : Fin l) (i : Str) =>
    Distinguishes A k (T k) V i (fixBit (context C j) i j false) (fixBit (context C j) i j true)
  have hgood : (1-recip U k)*((F.S k).card:ℝ) ≤ ((@Finset.filter _ good (fun i => Classical.propDecidable (good i)) (F.S k)).card:ℝ) := by
    have h := hb k hk (by omega)
    unfold AtLeastFraction at h
    dsimp only at h
    rw [show (1:ℝ)/2 - recip 4 k = 1/4 by norm_num [recip]] at h
    exact h
  apply (not_lt_of_ge _) hw
  apply keyBound F σ A ha k hk (h₀ k hk (by omega))
  rw [← eu k]
  apply cover (F.S k) good _ bad _ hgood
  · intro j
    convert hs k hk (by omega) (T k) (ht k) W.1 (context C j) hsmall j using 1
    congr 2
    ext i
    simp only [mem_filter]
    rfl
  intro i hi
  by_contra! hnone
  have hc := chain C i (tapProb A (T k) i) (recip V k) (fun j => le_of_not_gt (hnone j))
  have hr : (l:ℝ)*recip V k ≤ recip P₂ k := by
    rw [← ev k]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by unfold recip; positivity)
  exact (not_lt_of_ge (hc.trans hr)) hi.2.2
end
