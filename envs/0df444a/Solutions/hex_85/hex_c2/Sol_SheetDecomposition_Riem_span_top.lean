-- Prove2me | solution 1 for SheetDecomposition.Riem.span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:28.491014+00:00
-- url     : https://prove2.me/submissions/cf661adf-f4a5-4c8e-a40b-81fb9ae24105

import Definitions.hex_c4.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomial
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Theorems.hex_bd.hex_22.Thm_SheetDecomposition_Riem_imB_P
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_6a.hex_66.Thm_LevelTowerAlt_imB_P
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped TensorProduct
noncomputable section
open SheetDecomposition SheetDecomposition.Riem
open GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition.Riem
theorem _root_.solution (R : RiemLat E g Λ) : Submodule.span ℝ (Set.range R.P) = ⊤ := by
  classical
  have := R.free
  have := R.fin
  let b : Module.Basis (Fin (2 * g)) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ R.rank
  have hli : LinearIndependent ℝ fun k => R.P (b k) := by
    refine Fintype.linearIndependent_iff.2 fun r hr l => ?_
    obtain ⟨y, hy⟩ := R.unimod.2 (b.coord l)
    have h := congrArg (imB R.Hm (R.P y)) hr
    simp only [map_sum, map_smul, map_zero, imB_P, hy, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul] at h
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [Finsupp.single_apply, hk]) (by simp)] at h
    simpa using h
  have hcard : Fintype.card (Fin (2 * g)) = Module.finrank ℝ (Fin g → ℂ) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  have h := hli.span_eq_top_of_card_eq_finrank' hcard
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono (by
    rintro _ ⟨k, rfl⟩
    exact ⟨b k, rfl⟩)
end SheetDecomposition.Riem
