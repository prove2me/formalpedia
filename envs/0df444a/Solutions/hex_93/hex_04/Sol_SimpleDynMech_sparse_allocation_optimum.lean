-- Prove2me | solution 1 for SimpleDynMech.sparse_allocation_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:25:13.050484+00:00
-- url     : https://prove2.me/submissions/c2121148-f573-4731-98ca-3ac4fe415ddd

import Theorems.hex_1a.hex_2c.Thm_SimpleDynMech_coordinate_cut_replacement
import Theorems.hex_3c.hex_42.Thm_SimpleDynMech_cut_compact
import Theorems.hex_82.hex_94.Thm_SimpleDynMech_objective_limit
open SimpleDynMech Set Filter
open scoped Topology
private abbrev D := Icc (0:ℝ) 1
private abbrev Arr := ℕ → ℝ → ℝ
private abbrev valid (f : ℝ → ℝ) := MonotoneOn f D ∧ MapsTo f D D
private abbrev good (m : Market) (r : Arr) := ∀ t < m.T, valid (r t)
private theorem smono (a : ℝ) (b : Bool) : Monotone (singleStep a b) := by
  intro x y h
  cases b <;> simp only [singleStep,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> linarith

private theorem srange (a : ℝ) (b : Bool) (x : ℝ) :
    singleStep a b x ∈ ({0,1} : Set ℝ) := by
  cases b <;> simp [singleStep] <;> grind

private theorem validS (a : ℝ) (b : Bool) : MapsTo (singleStep a b) D D := by
  intro x _
  rcases srange a b x with h|h <;> simp_all [D]

private theorem singleMix (a : ℝ) (ha : a ∈ D) (b : Bool) : CutMixture 1 (singleStep a b) := by
  refine ⟨fun _ => a,fun _ => b,fun _ => 1,fun _ => ha,by simp,by simp,by simp⟩

private theorem mixValid {s : ℕ} {f : ℝ → ℝ} (hm : CutMixture s f) : valid f := by
  obtain ⟨a,b,w,ha,hw,hs,he⟩ := hm
  constructor
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (smono _ _ hxy) (hw i))
  · intro x hx
    rw [he x hx]
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((validS _ _ hx).1)),
      (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) ((validS _ _ hx).2))).trans hs.le⟩

private theorem monoMix {n N : ℕ} {f : ℝ → ℝ} (hm : CutMixture n f) (hle : n ≤ N) : CutMixture N f := by
  induction N,hle using Nat.le_induction with
  | base => exact hm
  | succ j _ ih =>
    obtain ⟨a,b,w,ha,hw,hs,he⟩ := ih
    exact ⟨Fin.cons 0 a,Fin.cons false b,Fin.cons 0 w,Fin.cases (by simp) (by simpa using ha),
      Fin.cases (by simp) (by simpa using hw),by simpa [Fin.sum_univ_succ] using hs,
      fun x hx => by simpa [Fin.sum_univ_succ] using he x hx⟩


private theorem improve (k : ℕ) (m : Market) {r : Arr} (hr : good m r) (j : ℕ) (hj : j ≤ m.T) :
    ∃ R : Arr, good m R ∧ (∀ t < j, CutMixture (k+1) (R t)) ∧
      (∀ _ : Fin k, allocationSold m R ≤ allocationSold m r) ∧ allocationRevenue m r ≤ allocationRevenue m R := by
  induction j with
  | zero => exact ⟨r,hr,by simp,fun _ => le_rfl,le_rfl⟩
  | succ j ih =>
    obtain ⟨R,hR,hc,hS,hV⟩ := ih (by omega)
    obtain ⟨R',he,hc',hS',hV'⟩ := coordinate_cut_replacement m k j (by omega) R hR
    refine ⟨R',?_,?_,fun i => (hS' i).trans (hS i),hV.trans hV'⟩
    · intro t ht
      by_cases h : t = j
      · subst t; exact mixValid hc'
      · rw [he t h]; exact hR t ht
    · intro t ht
      by_cases h : t = j
      · subst t; exact hc'
      · rw [he t h]; exact hc t (by omega)

private theorem zeroSold (m : Market) : allocationSold m (fun _ _ => 0) = 0 := by
  have e (t : ℕ) (v : ℝ) : serviceWeight m (fun _ => 1) (fun _ _ => 0) t v = 0 := by
    induction ht : m.T-t using Nat.strong_induction_on generalizing t with
    | h n ih =>
      rw [serviceWeight]
      split
      next h =>
        rw [ih (m.T-(t+1)) (by omega) (t+1) rfl]
        ring
      next => rfl
  simp [allocationSold,e]

theorem solution (m : Market) (k : ℕ) :
    ∃ r : ℕ → ℝ → ℝ, (∀ t < m.T, CutMixture (k+1) (r t)) ∧
      (∀ _ : Fin k, allocationSold m r ≤ m.I) ∧
      ∀ R : ℕ → ℝ → ℝ,
        (∀ t < m.T, MonotoneOn (R t) (Icc (0:ℝ) 1) ∧ MapsTo (R t) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)) →
        (∀ _ : Fin k, allocationSold m R ≤ m.I) → allocationRevenue m R ≤ allocationRevenue m r := by
  classical
  let K := {z : ℝ × ℝ | ∃ r : Arr, (∀ t < m.T, CutMixture (k+1) (r t)) ∧
    z = (allocationSold m r,allocationRevenue m r)}
  have hK : IsCompact K := by
    apply isCompact_iff_isSeqCompact.mpr
    intro z hz
    choose r hr he using hz
    obtain ⟨g,φ,hφ,hg,hl⟩ := cut_compact m.T (k+1) (fun n t => r n t) (fun n t => hr n t t.2)
    let r' (t : ℕ) := if h : t < m.T then g ⟨t,h⟩ else fun _ => (0:ℝ)
    have h := objective_limit m (fun n => r (φ n)) r' (fun n t ht => mixValid (hr _ t ht))
      (fun t ht v hv => by simpa [r',ht] using hl ⟨t,ht⟩ v hv)
    refine ⟨_,⟨r',fun t ht => by simpa [r',ht] using hg ⟨t,ht⟩,rfl⟩,φ,hφ,?_⟩
    change Tendsto (fun n => z (φ n)) _ _
    simpa only [he] using h.1.prodMk_nhds h.2
  let A := K ∩ {z | ∀ _ : Fin k, z.1 ≤ m.I}
  have hA : IsCompact A := hK.inter_right (by simp only [ofPred_forall]; exact isClosed_iInter (fun _ => isClosed_le continuous_fst continuous_const))
  have hz : good m (fun _ _ => 0) := fun _ _ => ⟨monotoneOn_const,fun _ _ => by simp [D]⟩
  obtain ⟨R,hR,hc,hS,hV⟩ := improve k m hz m.T le_rfl
  have hne : A.Nonempty := ⟨_,⟨R,hc,rfl⟩,fun i => (hS i).trans (by rw [zeroSold]; exact m.I_nonneg)⟩
  obtain ⟨z,hz,hmax⟩ := hA.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨g,hg,he⟩ := hz.1
  refine ⟨g,hg,fun i => by simpa [he] using hz.2 i,?_⟩
  intro f hf hI
  obtain ⟨b,hb,hc',hs',hv'⟩ := improve k m hf m.T le_rfl
  have hmem : (allocationSold m b, allocationRevenue m b) ∈ A :=
    ⟨⟨b,hc',rfl⟩,fun i => (hs' i).trans (hI i)⟩
  exact hv'.trans (by simpa [he] using hmax hmem)
