-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.FL_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:02:42.043295+00:00
-- url     : https://prove2.me/submissions/b465867e-753e-4729-8eda-874342def6bb

import Mathlib
import Definitions.hex_92.hex_6a.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsFunctionalNe
import Definitions.hex_44.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedF
import Theorems.hex_58.hex_e0.Thm_DiscreteGroups_sglob_DzRed_psi_cancel
import Theorems.hex_a1.hex_11.Thm_DiscreteGroups_sglob_DzRed_rep_mul_apply
import Theorems.hex_31.hex_76.Thm_DiscreteGroups_sglob_DzRed_tilde_corner_unip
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
variable {m : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (π : Representation ℂ (GL (Fin (m + 1)) (w.adicCompletion E)) V)
    (ρ₀ : Representation ℂ (GL (Fin m) (w.adicCompletion E)) V') (L : Module.Dual ℂ V) (l' : Module.Dual ℂ V')
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution (hL : IsFunctional ψ π L) (hl' : IsFunctional ψ⁻¹ ρ₀ l') (y : V) (v' : V')
    {u : GL (Fin m) (w.adicCompletion E)} (hu : u ∈ unipB (w.adicCompletion E) (Fin m)) (h : GL (Fin m) (w.adicCompletion E)) :
    FL π ρ₀ L l' y v' (u * h) = FL π ρ₀ L l' y v' h := by
  obtain ⟨u₁, hu₁, u₂, hu₂, e1, e2, e3⟩ := tilde_corner_unip hu h
  unfold FL
  rw [e1, e2, rep_mul_apply, rep_mul_apply, hL _ hu₁, hl' _ hu₂, e3, AddChar.inv_apply']
  exact psi_cancel _ _ _
end DiscreteGroups.sglob.DzRed
