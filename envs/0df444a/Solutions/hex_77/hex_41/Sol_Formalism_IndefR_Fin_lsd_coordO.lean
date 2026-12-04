-- Prove2me | solution 1 for Formalism.IndefR.Fin.lsd_coordO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:55:57.532539+00:00
-- url     : https://prove2.me/submissions/3d920564-d3f1-4385-b81b-108f574d4450

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_13.hex_a0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExApp
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LatticeVariant
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin
theorem _root_.solution : ∃ r : 𝓞 D.host.F, r ≠ 0 ∧ ∀ (x : 𝓞 D.host.E) (k : Fin (Module.finrank D.host.F D.host.E)),
    ∃ y : 𝓞 D.host.F, (r : D.host.F) * (Module.finBasis D.host.F D.host.E).repr (x : D.host.E) k = y := by
  let ω := NumberField.RingOfIntegers.basis D.host.E
  let b := Module.finBasis D.host.F D.host.E
  obtain ⟨⟨r, hr⟩, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 D.host.F))
    (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 D.host.E) × Fin (Module.finrank D.host.F D.host.E)))
    (fun p => b.repr ((ω p.1 : 𝓞 D.host.E) : D.host.E) p.2)
  refine ⟨r, nonZeroDivisors.ne_zero hr, fun x k => ?_⟩
  have hx : (x : D.host.E) = ∑ l, (ω.repr x l : ℤ) • ((ω l : 𝓞 D.host.E) : D.host.E) := by
    conv_lhs => rw [← ω.sum_repr x]
    push_cast
    rfl
  have hl : ∀ l, ∃ y : 𝓞 D.host.F, (r : D.host.F) * b.repr ((ω l : 𝓞 D.host.E) : D.host.E) k = y := by
    intro l
    obtain ⟨y, hy⟩ := h (l, k) (Finset.mem_univ _)
    exact ⟨y, by rw [show ((y : 𝓞 D.host.F) : D.host.F) = algebraMap (𝓞 D.host.F) D.host.F y from rfl, hy,
      Algebra.smul_def]⟩
  choose y hy using hl
  refine ⟨∑ l, (ω.repr x l : ℤ) • y l, ?_⟩
  rw [hx, map_sum, Finsupp.finset_sum_apply, Finset.mul_sum]
  have hc : ((∑ l, (ω.repr x l : ℤ) • y l : 𝓞 D.host.F) : D.host.F) =
      ∑ l, (ω.repr x l : ℤ) • ((y l : 𝓞 D.host.F) : D.host.F) := by
    rw [show ((∑ l, (ω.repr x l : ℤ) • y l : 𝓞 D.host.F) : D.host.F) =
      algebraMap (𝓞 D.host.F) D.host.F (∑ l, (ω.repr x l : ℤ) • y l) from rfl, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_zsmul _ _ _
  rw [hc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, ← hy l, zsmul_eq_mul, zsmul_eq_mul]
  ring
end Formalism.IndefR.Fin
