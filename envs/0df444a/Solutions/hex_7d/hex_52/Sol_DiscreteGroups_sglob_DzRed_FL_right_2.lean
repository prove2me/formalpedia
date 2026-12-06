-- Prove2me | solution 2 for DiscreteGroups.sglob.DzRed.FL_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:04.11777+00:00
-- url     : https://prove2.me/submissions/bf3d667c-7606-4b89-98eb-8c2796872d6d

import Mathlib
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_91.hex_d0.Def_Development_DiscreteGroups_GlobalIrreducibility_FLRight
import Theorems.hex_8a.hex_04.Thm_DiscreteGroups_sglob_DzIso_exists_of_mem_KOne
import Theorems.hex_76.hex_5d.Thm_DiscreteGroups_sglob_DzRed_corner_mul
import Theorems.hex_2b.hex_ca.Thm_DiscreteGroups_sglob_DzRed_corner_one
import Theorems.hex_2f.hex_ed.Thm_DiscreteGroups_sglob_DzRed_isLower_one
import Theorems.hex_8d.hex_ee.Thm_DiscreteGroups_sglob_DzRed_phi_corner
import Theorems.hex_87.hex_a8.Thm_DiscreteGroups_sglob_DzRed_phi_invT
import Theorems.hex_61.hex_cf.Thm_DiscreteGroups_sglob_DzRed_red_corner
import Theorems.hex_84.hex_c2.Thm_DiscreteGroups_sglob_DzRed_red_invT
import Theorems.hex_a1.hex_11.Thm_DiscreteGroups_sglob_DzRed_rep_mul_apply
import Theorems.hex_80.hex_1a.Thm_DiscreteGroups_sglob_DzRed_rep_one_apply
import Theorems.hex_51.hex_f4.Thm_DiscreteGroups_sglob_DzRed_tilde_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.GLp GlobalTheory.GLq GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker GroundTheory.Automorphic
  GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
variable {m : ℕ} (τ : FDRep ℂ (Gn g (m + 1))) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (π : Representation ℂ (GL (Fin (m + 1)) (w.adicCompletion E)) V)
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (L : Module.Dual ℂ V) (l' : Module.Dual ℂ V')
    (φ : τ →ₗ[ℂ] V)
include hi
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution
    (hφ : ∀ (κ : GL (Fin (m + 1)) ℤ_[g]) (x : τ),
      φ (τ.ρ (red g (m + 1) κ) x) = π (Matrix.GeneralLinearGroup.map i.toRingHom (inc g (m + 1) κ)) (φ x))
    (v' : V') (hv' : ∀ x : GL (Fin m) ℤ_[g], (∀ a b : Fin m, a < b → (red g m x : Mt g m) a b = 0) →
      ρ₀ (Matrix.GeneralLinearGroup.map i.toRingHom (inc g m x)) v' = v')
    (x : τ) (h : GL (Fin m) (w.adicCompletion E)) {k : GL (Fin m) (w.adicCompletion E)}
    (hk : k ∈ KOne (w.adicCompletion E) (Fin m)) :
    FL π ρ₀ L l' (φ x) v' (h * k) = FL π ρ₀ L l' (φ x) v' h := by
  obtain ⟨κ, h1, rfl⟩ := DzIso.exists_of_mem_KOne i hi hk
  unfold FL
  rw [corner_mul, tilde_mul, tilde_mul, rep_mul_apply, rep_mul_apply ρ₀, ← phi_invT,
    hv' _ (by rw [red_invT, h1, map_one]; exact isLower_one), ← phi_corner, ← phi_invT, ← hφ,
    red_invT, red_corner, h1, corner_one, map_one, rep_one_apply]
end DiscreteGroups.sglob.DzRed
