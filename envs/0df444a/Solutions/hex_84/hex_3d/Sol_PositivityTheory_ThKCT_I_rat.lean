-- Prove2me | solution 1 for PositivityTheory.ThKCT.I_rat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:17:51.145706+00:00
-- url     : https://prove2.me/submissions/62347da2-e785-4b8b-b4cf-b9e32582dbbd

import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_64.hex_3d.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaKernelGeneralIdentity
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_f0.hex_b4.Def_Development_WeilBound_ThetaLifts_SmallCones_SplitInv
import Theorems.hex_16.hex_88.Thm_PositivityTheory_ThKCT_polData_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (hT : ThetaBasic) {n d : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
    {χX χW om r s r' s'} (hp : IsPair B M χX χW om r s r' s') {Φ} (hΦ : Φ ∈ PolData B M) :
    ∀ γ ∈ ratU σ W.J, ∀ h, M.I om Φ (γ * h) = M.I om Φ h := by
  exact fun γ hγ h => by
    have hi := ((hT F E σ B n d X W M χX χW om r s r' s' hp).1 Φ (polData_le hp.good hΦ)).2.1
    simp only [Model.I]
    congr 1
    funext g
    simpa using hi 1 (one_mem _) γ hγ g h
