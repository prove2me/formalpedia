-- Prove2me | solution 1 for GlobalTheory.PlaceRestrict.wres_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:26:09.546509+00:00
-- url     : https://prove2.me/submissions/0b50ab56-3f7f-46de-ab54-19a3f745da2f

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_6f.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HPlaces
import Definitions.hex_60.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_WeakApprox
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
import Theorems.hex_2e.hex_4e.Thm_GlobalTheory_PlaceRestrict_val_aeval_congr
import Theorems.hex_1f.hex_be.Thm_GlobalTheory_PlaceRestrict_exists_gauss_variables
import Theorems.hex_23.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_admissible_over_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0 IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaceRestrict
open ReciprocityTheory.ChartRestriction.G.T0.ValuationResidueLemmas
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
namespace GlobalTheory.PlaceRestrict
theorem _root_.solution (d : Data K ι Ω WT A) (hd : d.AxH 𝒜) (h : d.S1)
    (la : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ι) :
    Set.InjOn (d.Wres c) (d.PlOver la c) := by
  intro w hw w' hw' heq
  obtain ⟨-, -, j0, hj0, hint, -⟩ := d.admissible_over_prime hd h la c w hw
  obtain ⟨t, hsurj, hG⟩ := exists_gauss_variables d hd la c j0 hj0
  obtain ⟨ht, hi⟩ := hG w hw hint
  obtain ⟨ht', hi'⟩ := hG w' hw' (heq ▸ hint)
  have hres : ∀ x : Ω c, w (algebraMap (Ω c) (OmS (Ω c) d.D d.N) x) =
      w' (algebraMap (Ω c) (OmS (Ω c) d.D d.N) x) := fun x => by
    change d.Wres c w x = d.Wres c w' x
    rw [heq]
  have hpoly : ∀ P : MvPolynomial (SVar d.D d.N) (Ω c),
      w (algebraMap _ (OmS (Ω c) d.D d.N) P) = w' (algebraMap _ (OmS (Ω c) d.D d.N) P) := by
    intro P
    obtain ⟨Q, hQ⟩ := hsurj P
    rw [← hQ]
    exact val_aeval_congr w w' t ht hi ht' hi' hres Q
  apply AddValuation.ext
  intro x
  obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (SVar d.D d.N) (Ω c)) x
  rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_inv,
    AddValuation.map_inv, hpoly, hpoly]
end GlobalTheory.PlaceRestrict
