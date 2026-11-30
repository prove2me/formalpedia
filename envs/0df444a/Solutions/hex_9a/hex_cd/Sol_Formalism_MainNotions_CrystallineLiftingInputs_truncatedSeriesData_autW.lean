-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.autW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:06:20.506463+00:00
-- url     : https://prove2.me/submissions/b02c4f8c-e38b-48eb-901a-e4f4229d45f3

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_e9.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerMulOfConstantCoeffZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_d0.Thm_Formalism_MainNotions_UnusedSlot80_LG_aut_core
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_da.hex_d3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LG____X_eq_5c7691e58842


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
    (∀ f, ∃ H, W.γ₀ W.gam f - f = ((1 + PowerSeries.X) ^ (PD.p ^ 1) - 1) * H) ∧
    (∀ P Rr : PowerSeries O, P * Rr = (1 + PowerSeries.X) ^ (PD.p ^ 1) - 1 →
      ∃ H, W.γ₀ W.gam P - algebraMap O (PowerSeries O) (algebraMap R O z) * P = P ^ 2 * H) := by
  have hl : 2 ≤ PD.p := PD.hp.two_le
  obtain ⟨m, hm⟩ := hz1
  have hc : z = 1 + ((PD.p : ℕ) : R) ^ 1 * m := by rw [pow_one, ← hm]; ring
  have h1 : PowerSeries.coeff 1 (W.γ₀ W.gam PowerSeries.X) = algebraMap R O z := by
    rw [(W.γ₀_X W.gam).2, hz]
  exact Formalism.MainNotions.UnusedSlot80.LG.aut_core W.φ₀ (W.γ₀ W.gam) PD.p hl (Formalism.MainNotions.UnusedSlot80.LG.φ₀_X_eq W) (W.γ₀_comm _)
    (W.γ₀_X W.gam).1 z m 1 hc h1
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
