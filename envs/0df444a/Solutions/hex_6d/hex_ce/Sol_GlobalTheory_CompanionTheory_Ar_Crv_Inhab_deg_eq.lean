-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:17:39.553963+00:00
-- url     : https://prove2.me/submissions/ed20654b-ca12-40b2-8eac-1940c98d3435

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_v_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution [FiniteDimensional K V]
    {L : C.I → AddSubgroup V} (b : C.I → Module.Basis (Fin (Module.finrank K V)) K V)
    (h : ∀ i, IsLatOf C i (b i) (L i)) :
    deg C L = ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i ((Module.finBasis K V).det (b i))) := by
  refine finsum_congr fun i => ?_
  have hex : ∃ b : Module.Basis (Fin (Module.finrank K V)) K V, IsLatOf C i b (L i) := ⟨_, h i⟩
  have : IsLatOf C i (locBasis C i (L i)) (L i) := by
    rw [locBasis, dif_pos hex]; exact hex.choose_spec
  rw [← Module.Basis.det_mul_det _ (b i), map_mul, v_det C (h i) this, mul_one]
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
