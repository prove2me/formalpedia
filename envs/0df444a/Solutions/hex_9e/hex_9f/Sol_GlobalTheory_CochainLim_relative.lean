-- Prove2me | solution 1 for GlobalTheory.CochainLim.relative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:30:14.983614+00:00
-- url     : https://prove2.me/submissions/afe178c5-7f12-4a8a-87f5-c864be062806

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContCxOfDegreewise
import Theorems.hex_1e.hex_e7.Thm_GlobalTheory_CochainLim_Q_base
import Theorems.hex_a8.hex_44.Thm_GlobalTheory_CochainLim_Q_of_Q_sub_one
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CochainLim
universe v u w w'
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I : Type w} [Category.{w'} I] [IsCofiltered I] {K : I ⥤ CochainComplex C ℤ} (c : Cone K)
  (L : CochainComplex C ℤ)
namespace GlobalTheory.CochainLim
theorem _root_.solution
    (hK : ∀ i (p : ℤ), 0 < p → IsZero ((K.obj i).X p)) (hc : ∀ p : ℤ, 0 < p → IsZero (c.pt.X p))
    (hL : ∀ p : ℤ, p < 0 → IsZero (L.X p))
    (hA : ∀ (p s : ℤ) (t : c.pt.X p ⟶ L.X s), t ≫ L.d s (s + 1) = 0 →
      ∃ (i : I) (u : (K.obj i).X p ⟶ L.X s) (y : c.pt.X p ⟶ L.X (s - 1)),
        u ≫ L.d s (s + 1) = 0 ∧ (c.π.app i).f p ≫ u = t + y ≫ L.d (s - 1) s)
    (hB : ∀ (p s : ℤ) (i : I) (u : (K.obj i).X p ⟶ L.X s), u ≫ L.d s (s + 1) = 0 →
      (∃ y : c.pt.X p ⟶ L.X (s - 1), (c.π.app i).f p ≫ u = y ≫ L.d (s - 1) s) →
      ∃ (k : I) (f : k ⟶ i) (y : (K.obj k).X p ⟶ L.X (s - 1)), (K.map f).f p ≫ u = y ≫ L.d (s - 1) s)
    (n m : ℤ) (hnm : n + 1 = m) (i : I) (w : Cochain (K.obj i) L m) (z : Cochain c.pt L n)
    (hw : δ m (m + 1) w = 0) (hz : δ n m z = pb (c.π.app i) w) :
    ∃ (k : I) (f : k ⟶ i) (b : Cochain (K.obj k) L n) (y : Cochain c.pt L (n - 1)),
      δ n m b = pb (K.map f) w ∧ pb (c.π.app k) b = z + δ (n - 1) n y := by
  have hA' : ∀ (p s s' : ℤ), s' + 1 = s → ∀ t : c.pt.X p ⟶ L.X s', t ≫ L.d s' s = 0 →
      ∃ (i : I) (u : (K.obj i).X p ⟶ L.X s') (y : c.pt.X p ⟶ L.X (s' - 1)),
        u ≫ L.d s' s = 0 ∧ (c.π.app i).f p ≫ u = t + y ≫ L.d (s' - 1) s' := by
    intro p s s' h
    subst h
    exact hA p s'
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = -|m| - 2 := ⟨_, rfl⟩
  have hall : ∀ k : ℕ, Q c L n m (a + k) := by
    intro k
    induction k with
    | zero =>
      simpa using Q_base c L hL n m a (by linarith [le_abs_self m]) (by linarith [le_abs_self m])
    | succ k ih =>
      have := Q_of_Q_sub_one c L hA' hB n m hnm (a + (k + 1 : ℕ)) (by
        rw [show a + ((k + 1 : ℕ) : ℤ) - 1 = a + k by push_cast; ring]; exact ih)
      exact this
  have h0 := hall (-a).toNat
  rw [show a + ((-a).toNat : ℤ) = 0 by
    have : 0 ≤ -a := by rw [ha]; linarith [abs_nonneg m]
    omega] at h0
  exact h0 i w z hw hz (fun p q h hp => (hK i p hp).eq_of_src _ _) (fun p q h hp => (hc p hp).eq_of_src _ _)
end GlobalTheory.CochainLim
