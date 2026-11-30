-- Prove2me | solution 1 for P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_h_q_of_32f4aa8748c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:14:36.5498+00:00
-- url     : https://prove2.me/submissions/6c763ce4-df7e-40b2-9edf-6e55206f58fa

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_54.hex_86.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_qZ
import Theorems.hex_9a.hex_cd.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_autW
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_88.hex_b3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_div__d3d4d31065ba


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [IsDomain O] [CharZero O] (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (z : R)
    (hz : ((W.χΓ W.gam : Oˣ) : O) = algebraMap R O z) (hz1 : ((PD.p : ℕ) : R) ∣ z - 1) :
    ∃ r ∈ W.AΔ, W.γA W.gam (Formalism.MainNotions.LiftingTheory.qp W) =
      (algebraMap O (LetA O n) (W.χΓ W.gam : O) + Formalism.MainNotions.LiftingTheory.qp W * r) * Formalism.MainNotions.LiftingTheory.qp W := by
  have hLR := Formalism.MainNotions.LiftingTheory.lifta_ring_of W hR
  obtain ⟨-, hB⟩ := autW W hR z hz hz1
  obtain ⟨w, hZ⟩ := qZ W hR
  choose H hH using fun i => hB (Formalism.MainNotions.LiftingTheory.qp W i) (PowerSeries.X * (w : LetA O n) i) (by rw [hZ i]; ring)
  have hq := Formalism.MainNotions.LiftingTheory.lifta_qΔ W hLR.πΔ
  have he : W.γA W.gam (Formalism.MainNotions.LiftingTheory.qp W) =
      (algebraMap O (LetA O n) (W.χΓ W.gam : O) + Formalism.MainNotions.LiftingTheory.qp W * fun i => H i) * Formalism.MainNotions.LiftingTheory.qp W := by
    funext i
    show W.γ₀ W.gam (Formalism.MainNotions.LiftingTheory.qp W i) = _
    rw [sub_eq_iff_eq_add.mp (hH i), Pi.mul_apply, Pi.add_apply, Pi.mul_apply, Pi.algebraMap_apply, hz]
    ring
  refine ⟨fun i => H i, ?_, he⟩
  apply Formalism.MainNotions.LiftingTheory.lifta_divΔ W (Formalism.MainNotions.LiftingTheory.qp W ^ 2) _ (W.AΔ.pow_mem hq 2) (by rw [map_pow]; exact hLR.qU.pow 2)
  have : Formalism.MainNotions.LiftingTheory.qp W ^ 2 * (fun i => H i) =
      W.γA W.gam (Formalism.MainNotions.LiftingTheory.qp W) - algebraMap O (LetA O n) (W.χΓ W.gam : O) * Formalism.MainNotions.LiftingTheory.qp W := by
    rw [he]; ring
  rw [this]
  exact W.AΔ.sub_mem (Formalism.MainNotions.LiftingTheory.tr_γA_mem W W.gam hq) (W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) hq)
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
