-- Prove2me | solution 1 for DiscreteGroups.sglob.DzRed.supp_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:56.355974+00:00
-- url     : https://prove2.me/submissions/6d35a12d-984c-4122-bc27-530b6ba95f8e

import Mathlib
import Definitions.hex_38.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_StepDown
import Definitions.hex_2c.hex_2e.Def_Development_DiscreteGroups_GlobalIrreducibility_SuppConst
import Theorems.hex_51.hex_07.Thm_DiscreteGroups_sglob_DzRed_step_down
import Theorems.hex_ff.hex_cc.Thm_DiscreteGroups_sglob_DzRed_step_up
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
  {ψ₀ : AddChar (ZMod g) Circle} {ψ : AddChar (w.adicCompletion E) Circle}
include hi
namespace DiscreteGroups.sglob.DzRed
theorem _root_.solution (hψ : ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x)) (h0 : ψ₀ ≠ 1) {n : ℕ}
    (τ : FDRep ℂ (Gn g n)) (hτ : IsCusp τ.character) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (φ : τ →ₗ[ℂ] V)
    (hφ : ∀ (κ : GL (Fin n) ℤ_[g]) (x : τ),
      φ (τ.ρ (red g n κ) x) = π (Matrix.GeneralLinearGroup.map i.toRingHom (inc g n κ)) (φ x))
    (L : Module.Dual ℂ V) (hL : IsFunctional ψ π L) (x : τ) (d : Fin n → ℤ)
    (h : L (π (Iwasawa.torusPow (w.adicCompletion E) n d) (φ x)) ≠ 0) : ∀ a b, d a = d b := by
  have hcons : ∀ (j : ℕ) (hj : j + 1 < n), d ⟨j, by omega⟩ = d ⟨j + 1, hj⟩ := by
    intro j hj
    rcases lt_trichotomy (d ⟨j, by omega⟩) (d ⟨j + 1, hj⟩) with hlt | heq | hgt
    · exact absurd (step_up i hi hψ h0 τ π φ hφ L hL x d ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl hlt) h
    · exact heq
    · exact absurd (step_down i hi hψ τ hτ π φ hφ L hL x d ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl hgt) h
  have hall : ∀ (j : ℕ) (hj : j < n), d ⟨j, hj⟩ = d ⟨0, by omega⟩ := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih => intro hj; rw [← hcons j hj, ih (by omega)]
  intro a b
  exact (hall a.val a.isLt).trans (hall b.val b.isLt).symm
end DiscreteGroups.sglob.DzRed
