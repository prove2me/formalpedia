-- Prove2me | solution 1 for GroundTheory.ProfCoh.charEquiv_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:43.866484+00:00
-- url     : https://prove2.me/submissions/cc0314f6-d7ff-4dfc-a462-f04b9a635972

import Mathlib
import Definitions.hex_b3.hex_49.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGS
import Definitions.hex_fd.hex_c4.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSFull
import Theorems.hex_92.hex_29.Thm_GroundTheory_ProfCoh_precompPos_apply
import Theorems.hex_7d.hex_0f.Thm_GroundTheory_ProfCoh_precompPos_charEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.LocalField Function
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ)
variable {Ω : Type u} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {S n}
namespace GroundTheory.ProfCoh
theorem _root_.solution [IsAlgClosure K Ω] (hS : S.Finite) [NeZero n] (h : Odd n ∨ IsTotallyComplex K)
    (χ : ContinuousMonoidHom (galUnramifiedOutside K Ω S) (Multiplicative (ZMod n))) (x : IdeleGroup K)
    (g : Gal(Ω/K))
    (hg : ∀ (y : Ω) (hy : y ∈ maximalAbelianExtension K Ω),
      g y = (artinMap K Ω (IdeleClassGroup.mk K x) ⟨y, hy⟩ : Ω)) :
    charEquiv Ω hS h χ (SIdeleClassGroup.mk S x) =
      χ (AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S) g) := by
  rw [← precompPos_apply, precompPos_charEquiv, charToSIdelePos_mk_eq χ x g hg]
end GroundTheory.ProfCoh
