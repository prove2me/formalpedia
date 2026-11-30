-- Prove2me | solution 1 for PI.OmLocU.redT_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:15.218991+00:00
-- url     : https://prove2.me/submissions/a9490e96-b838-40cf-8f98-d850687ed8e3

import Mathlib
import Definitions.hex_cd.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfOpen
import Definitions.hex_60.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfIdxV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (ϖ : Fv F v) :
    (redT v Λ a ϖ).ker = (lamP v Λ a ϖ).addSubgroupOf (lamA v Λ a) := by
  ext X
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    have hi : ∀ i, ∃ z ∈ latLoc (E := E) v Λ, sc (E := E) v ϖ • z = (X : TupV (E := E) v n a) i := by
      intro i
      have h1 := congrFun h i
      change (QuotientAddGroup.mk _ : latA v Λ ⧸ _) = 0 at h1
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h1
      obtain ⟨z, hz, hze⟩ := h1
      exact ⟨z, hz, hze⟩
    choose Z hZ hZe using hi
    exact ⟨Z, hZ, funext hZe⟩
  · rintro ⟨Z, hZ, hZe⟩
    funext i
    change (QuotientAddGroup.mk _ : latA v Λ ⧸ _) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨Z i, hZ i, congrFun hZe i⟩
end PI.OmLocU
