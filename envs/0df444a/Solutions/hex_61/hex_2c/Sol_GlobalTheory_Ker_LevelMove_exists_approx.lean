-- Prove2me | solution 1 for GlobalTheory.Ker.LevelMove.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:37:40.143156+00:00
-- url     : https://prove2.me/submissions/918509d8-4211-436e-8cb7-00af53a45645

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_a2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLawsStatement
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevelStatement
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransportStatement
import Definitions.hex_1e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinitePointsCarryLatticeVacuumToMovedVacuumStatement
import Definitions.hex_62.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DefiniteGroupVacuumPhaseIndependentOfLatticeStatement
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RowsCongrOfTrivialAtLevelStatement
import Definitions.hex_7b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilPairLevelTrivialMapsLevelVector
import Theorems.hex_6e.hex_93.Thm_GlobalTheory_Ker_LevelMove_heisO_add_two
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d9.hex_b6.Thm_GlobalTheory_FinTranslate_isThetaFunO_heisO
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_Ker_HatLat_hatA_tens
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.LevelMove
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.LevelMove
theorem _root_.solution (C : Ctx S T) {Λ : Lt D.host.E S.rank} {L : Lt D.host.E T.rank}
    (hΛ : Λ.FG ∧ Submodule.span D.host.E (Λ : Set (Fin S.rank → D.host.E)) = ⊤)
    (hL : L.FG ∧ Submodule.span D.host.E (L : Set (Fin T.rank → D.host.E)) = ⊤)
    {f : WO S T → ℂ} (hf : C.IsTh f) {u : WO S T} (hu : u ∈ hatA S T (tens Λ L)) {M : ℕ} (hM : 0 < M) :
    ∃ y ∈ tens Λ L, ∃ u' ∈ hatA S T (tens Λ L), u = finW S T y + M • u' ∧
      C.rho (-finW S T y) f = C.rho (-u) f := by
  obtain ⟨-, -, h3, h4, -⟩ := HatLat.hatA_tens D S T C Λ L hΛ hL
  obtain ⟨U, hU, hUf⟩ := hf.level
  obtain ⟨U', hU', hUf'⟩ := (FinTranslate.isThetaFunO_heisO C.std.1.1 C.std.1.2.1 hf (h3 _ (neg_mem hu)).1).level
  obtain ⟨N, hN, hNU⟩ := h4 (U ⊓ U') (hU.inter hU')
  obtain ⟨y, hy, u', hu', e⟩ := (h3 u hu).2 (2 * (N * M)) (by positivity)
  have hm := nsmul_mem hu' M
  have hfin := (h3 _ (nsmul_mem hm N)).1
  refine ⟨y, hy, (2 * N) • u', nsmul_mem hu' _, ?_, ?_⟩
  · rw [e, smul_smul]; congr 2; ring
  · have : -finW S T y = -u + 2 • N • M • u' := by
      rw [e, smul_smul, smul_smul, mul_assoc]; abel
    rw [this]
    exact heisO_add_two _ _ _ _ (hUf _ (hNU _ hm).1 hfin) (hUf' _ (hNU _ hm).2 hfin)
end GlobalTheory.Ker.LevelMove
