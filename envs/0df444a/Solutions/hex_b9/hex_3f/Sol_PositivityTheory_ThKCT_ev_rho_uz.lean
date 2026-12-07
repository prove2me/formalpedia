-- Prove2me | solution 1 for PositivityTheory.ThKCT.ev_rho_uz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:59.723069+00:00
-- url     : https://prove2.me/submissions/954df0a7-b8a6-4125-95c5-d6534e453a23

import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_58.hex_7f.Def_Development_WeilBound_ThetaLifts_SmallCones_ExpAlg
import Theorems.hex_4d.hex_f1.Thm_PositivityTheory_ThKCT_rho_comm
import Theorems.hex_6c.hex_da.Thm_PositivityTheory_ThKCT_rho_mem
import Theorems.hex_29.hex_f3.Thm_PositivityTheory_ThKCT_e_rho_lin_eq
import Theorems.hex_5e.hex_08.Thm_PositivityTheory_ThKCT_sy_lin_uz
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ m : ℕ} {B : Base F E} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {M : Model σ X W} {M₁ : Model σ X₁ W₁} {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E}
  {I : Set (Ten F E n d)} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} {u z : Fin m → Matrix (Fin n) (Fin d) E}
namespace PositivityTheory.ThKCT
theorem _root_.solution (h : IsStd B.ψ) (he : IsEv B M M₁ ι ι' I e) (hP : Polar σ X W X₁ W₁ ι ι' I u z) (y t : Fin m → AF F)
    {Φ} (hΦ : Φ ∈ schA F (Fin n × Fin d)) :
    e (M.co.rho B.ψ (lin u y) (M.co.rho B.ψ (lin z t) Φ)) = B.ψ (-(y ⬝ᵥ t)) • e (M.co.rho B.ψ (lin u y) Φ) := by
  rw [rho_comm, map_smul, e_rho_lin_eq h he hP t (rho_mem M h _ hΦ), ← sy_lin_uz M hP.toDual]
end PositivityTheory.ThKCT
