-- Prove2me | solution 1 for GlobalTheory.VacLocEig.isVac_iff_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:28:20.447887+00:00
-- url     : https://prove2.me/submissions/06f72627-65b3-4432-88d5-69a0ac837c00

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumVectorIffLatticeEigen
import Theorems.hex_2d.hex_d2.Thm_GlobalTheory_VacLocEig_acts_eq_of_rest
import Theorems.hex_3d.hex_4f.Thm_GlobalTheory_LatVac_latAtV_at_stable
import Theorems.hex_a2.hex_94.Thm_GlobalTheory_RestComplement_exists_rest_ne_zero
import Theorems.hex_5c.hex_3b.Thm_GlobalTheory_VacBridge_rho_acts_locCo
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
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.VacLocEig
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.VacLocEig
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
    {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (ψ : AddChar (AF F) ℂ) (v : Pl F) (φ : (Fin n × Fin d → Fv F v) → ℂ) :
    M.IsVac ψ v φ ↔ φ ∈ SB _ ∧ φ ≠ 0 ∧ ∃ θ : 𝓞 E, (θ : E) + σ θ = 1 ∧ ∀ γ ∈ latAtV X W v,
      schr (GlobalTheory.LatVac.psiAt ψ v) (GlobalTheory.LatVac.locCo M.co v γ) φ =
        ψ (⅟(2 : AF F) * symp (R := AF F) (cA σ) (inclR (F := F) (AF F) (θ : E)) (incM F X.J) (incM F W.J) γ γ) • φ := by
  have hat := (GlobalTheory.LatVac.latAtV_at_stable X W v).1
  unfold Model.IsVac
  constructor
  · rintro ⟨hSB, hne, θ, hθ, h⟩
    refine ⟨hSB, hne, θ, hθ, fun γ hγ => ?_⟩
    obtain ⟨r, hr, x₀, hx₀⟩ := GlobalTheory.RestComplement.exists_rest_ne_zero v φ hSB
    exact acts_eq_of_rest v hr hx₀ _ _ _ (GlobalTheory.VacBridge.rho_acts_locCo M.co ψ v γ (hat γ hγ) φ) (h γ hγ)
  · rintro ⟨hSB, hne, θ, hθ, h⟩
    refine ⟨hSB, hne, θ, hθ, fun γ hγ => ?_⟩
    rw [← h γ hγ]
    exact GlobalTheory.VacBridge.rho_acts_locCo M.co ψ v γ (hat γ hγ) φ
end GlobalTheory.VacLocEig
