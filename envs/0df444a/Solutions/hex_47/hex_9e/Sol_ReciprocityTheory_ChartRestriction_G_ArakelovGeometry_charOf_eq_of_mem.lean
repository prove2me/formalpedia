-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.charOf_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:05.915412+00:00
-- url     : https://prove2.me/submissions/3ecaeda7-957e-45b4-ac92-f31ace13ebb4

import Definitions.hex_a7.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AbsProdSubProdSubLinLe
import Definitions.hex_5f.hex_cc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_LengthLocQuotEqZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {W : Ideal (MRing ι)} (hW : W.IsPrime) {p : ℕ} (hp : p.Prime)
    (hpW : (p : MRing ι) ∈ W) : charOf W = p := by
  have hp' : (p : ℤ) ∈ W.comap (C : ℤ →+* MRing ι) := by
    rw [Ideal.mem_comap, map_natCast]; exact hpW
  have hdvd := (Submodule.IsPrincipal.mem_iff_generator_dvd _).1 hp'
  have hd : charOf W ∣ p := Int.natAbs_dvd_natAbs.2 hdvd
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · exfalso
    have hu : IsUnit (Submodule.IsPrincipal.generator (W.comap (C : ℤ →+* MRing ι))) :=
      Int.isUnit_iff_natAbs_eq.2 h1
    have h1m : (1 : ℤ) ∈ W.comap (C : ℤ →+* MRing ι) :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd _).2 hu.dvd
    rw [Ideal.mem_comap, map_one] at h1m
    exact hW.ne_top ((Ideal.eq_top_iff_one _).2 h1m)
  · exact h1
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
