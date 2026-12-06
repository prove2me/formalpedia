-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:51.771698+00:00
-- url     : https://prove2.me/submissions/f68639a9-9dfb-44bf-8e48-d2c530898ab7

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_68.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstAn
import Theorems.hex_5e.hex_78.Thm_GlobalTheory_ThK_Dbl_TC_Ker_int
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_ThK_Dbl_TC_theta_add
import Theorems.hex_7b.hex_39.Thm_GlobalTheory_ThK_Dbl_TC_theta_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n n' d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
attribute [local instance] GlobalTheory.ThK.Dbl.TC.borelU
attribute [local instance] GlobalTheory.ThK.Dbl.TC.topU
variable {θ : UA σ X.J → UA σ W.J → ℂ} {φ : UA σ W.J → ℂ} {μ : Measure (UA σ W.J)} {D : Set (UA σ W.J)}
theorem solution {om : Rep σ X W} (hp : ∀ x, ∀ Ψ ∈ schA F (Fin n × Fin d), om x Ψ ∈ schA F _)
    (hk : ∀ Ψ ∈ schA F (Fin n × Fin d), Ker (theta om Ψ)) (hD : μ D < ⊤) {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    (P : Submodule ℂ Q) (C : Q →ₗ[ℂ] (UA σ W.J → ℂ)) (hr : ∀ Φ ∈ P, IsRapid (C Φ)) (g : UA σ X.J) :
    ∃ L : Q →ₗ[ℂ] Fn F n d →ₛₗ[starRingEnd ℂ] ℂ, ∀ Φ ∈ P, ∀ Ψ ∈ schA F _, L Φ Ψ = th om μ D (C Φ) Ψ g := by
  obtain ⟨q, hq⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  obtain ⟨q', hq'⟩ := (schA F (Fin n × Fin d)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have i := fun (a : Q) (b : Fn F n d) => (hk _ (q' b).2).int (hr _ (q a).2) hD g
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => th om μ D (C (q a)) (q' b) g) (fun a a' b => ?_)
    (fun c a b => ?_) (fun a b b' => ?_) fun c a b => ?_, fun Φ hΦ Ψ hΨ => ?_⟩
  · simp only [th, pet, map_add, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (i a b) (i a' b)
  · simp only [th, pet, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply]
  · simp only [th, pet, map_add, Submodule.coe_add, theta_add hp (q' b).2 (q' b').2, star_add, mul_add]
    exact integral_add (i a b) (i a b')
  · simp only [th, pet, map_smul, Submodule.coe_smul, theta_smul, star_mul', smul_eq_mul, mul_left_comm _ (star c),
      integral_const_mul]
    rfl
  · have e : q Φ = ⟨Φ, hΦ⟩ := LinearMap.congr_fun hq ⟨Φ, hΦ⟩
    have e' : q' Ψ = ⟨Ψ, hΨ⟩ := LinearMap.congr_fun hq' ⟨Ψ, hΨ⟩
    change th om μ D (C (q Φ)) (q' Ψ) g = _
    rw [e, e']
