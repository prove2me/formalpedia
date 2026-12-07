-- Prove2me | solution 1 for GlobalTheory.ConeInfCont.locOpInf_rho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:21.261371+00:00
-- url     : https://prove2.me/submissions/2e186110-f0fd-4cbb-89d4-9a3165c6a29b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
import Definitions.hex_02.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralUnfold
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_4b.hex_2a.Thm_GlobalTheory_EvZeroInf_eq_of_pure_eq
import Theorems.hex_ef.hex_d6.Thm_GlobalTheory_EvZeroInf_finPart_add
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_ThK_locOpInf_rho
import Theorems.hex_e9.hex_f6.Thm_GlobalTheory_XTermDecay_finOp_arch
import Theorems.hex_2b.hex_80.Thm_GlobalTheory_XTermDecay_schr_pureA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeInfCont
open GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.Published.Metaplectic
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ConeInfCont
theorem _root_.solution {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    (hM : M.IsGood ψ) (u : Matrix (Fin n) (Fin d) (AE F E)) (f : SInf F (Fin n × Fin d)) :
    locOpInf (M.co.rho ψ (partInf F u)) f = archOp (archW (M.co.e (partInf F u))) f := by
  have h1 : M.co.rho ψ (partInf F u) (pure f M.vac) = pure (locOpInf (M.co.rho ψ (partInf F u)) f) M.vac :=
    (locOpInf_rho M.co hψ u f).1 _ ⟨fun x z hz => finPart_add _ x z hz,
      GlobalTheory.TensUniq.pure_mem_schA f _ (fun v => (hM.vac v).1) hM.std⟩
  refine eq_of_pure_eq _ (fun v => (hM.vac v).2.1) hM.std _ _ ?_
  rw [← h1]
  have h2 := schr_pureA ψ hψ (M.co.e (partInf F u)) f fun y => ∏ᶠ v, M.vac v fun i => evalV F v (y i)
  have h3 : M.co.e (partInf F u) = mk (realAd F 1).1 0 • M.co.e u := map_smul M.co.e _ _
  rw [show finOp ψ _ (M.co.e (partInf F u)) = _ from h3 ▸ finOp_arch ψ _ _ _] at h2
  exact h2
end GlobalTheory.ConeInfCont
