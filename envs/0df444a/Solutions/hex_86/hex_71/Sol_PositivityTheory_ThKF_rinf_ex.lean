-- Prove2me | solution 1 for PositivityTheory.ThKF.rinf_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:38:02.196727+00:00
-- url     : https://prove2.me/submissions/9d30ef0d-787d-446a-9c07-2088d4b7dabd

import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Theorems.hex_42.hex_9d.Thm_P2M_PositivityTheory_ThKF_one_at__5e974caf4b04
import Theorems.hex_6d.hex_90.Thm_PositivityTheory_ThKF_kinf_one
import Theorems.hex_15.hex_17.Thm_PositivityTheory_ThKF_pol_lie
import Theorems.hex_28.hex_28.Thm_PositivityTheory_ThKF_pol_k
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
namespace PositivityTheory.ThKF
theorem _root_.solution (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) (hp : IsPair B M χX χW om r s r' s') (i) {f}
    (hf : f ∈ M.Pol B.ψ B.emb) : ∃ g ∈ M.Pol B.ψ B.emb, ∀ g', RInf B om i f g' ↔ g' = g := by
  rcases i with γ | k
  · exact pol_lie hO hL hQ hp (γ := 1) ⟨continuous_const, fun _ => one_at' _⟩ γ.2 hf
  · exact pol_k hO hQ hp (kinf_one _) k.2 hf
end PositivityTheory.ThKF
