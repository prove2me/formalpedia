-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.sum_proj_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:23:25.327133+00:00
-- url     : https://prove2.me/submissions/87dad262-9777-4a13-90a8-d08109567ff6

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_13.hex_c0.Thm_GlobalTheory_ZH_ThetaSys_isUnit_natCard
import Theorems.hex_bc.hex_ac.Thm_GlobalTheory_ZH_ThetaSys_nsmul_eq_zero_of_forall_hom
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_ZH_ThetaSys_sum_psi
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_ZH_ThetaSys_proj_eq_sum
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}
variable (S)
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution [IsDomain o] (T : AddSubgroup S.Gam) [Fintype (T →+ ZMod S.N)] : ∑ c, S.proj T c = 1 := by
  have := Fintype.ofFinite T
  have h1 : ∀ t : T, ∑ c : T →+ ZMod S.N, S.psi (-(c t)) • S.ρ t =
      (∑ c : T →+ ZMod S.N, S.psi (-(c t))) • (1 : Matrix S.J S.J o) := fun t => by
    rw [← Finset.sum_smul]
    by_cases h : ∀ c : T →+ ZMod S.N, c t = 0
    · rw [S.ρ_one _ (S.nsmul_eq_zero_of_forall_hom h)]
    · have h2 := S.sum_psi (-(AddMonoidHom.eval t) : (T →+ ZMod S.N) →+ ZMod S.N)
      rw [if_neg fun h3 => h fun c => neg_eq_zero.1 (DFunLike.congr_fun h3 c)] at h2
      rw [show ∑ c : T →+ ZMod S.N, S.psi (-(c t)) = 0 from h2, zero_smul, zero_smul]
  have h2 : ∀ c : T →+ ZMod S.N, ∑ t : T, S.psi (-(c t)) = if c = 0 then (Nat.card T : o) else 0 := fun c => by
    have := S.sum_psi (-c)
    simpa only [neg_eq_zero, AddMonoidHom.neg_apply, Nat.card_eq_fintype_card] using this
  simp only [proj_eq_sum]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun t _ => h1 t, ← Finset.sum_smul, Finset.sum_comm,
    Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), smul_smul,
    Ring.inverse_mul_cancel _ (S.isUnit_natCard T), one_smul]
end GlobalTheory.ZH.ThetaSys
