-- Prove2me | solution 1 for Formalism.L2.Pj.CurveLoc.one_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:45:52.223213+00:00
-- url     : https://prove2.me/submissions/e338e7cc-8eba-4b15-833a-a63561db0a35

import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_5a.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveCountA
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Theorems.hex_63.hex_9b.Thm_Formalism_L2_Pj_CurveLoc_secOf_self
import Theorems.hex_67.hex_95.Thm_Formalism_L2_Pj_CurveLoc_secOf_mem
import Theorems.hex_ec.hex_4e.Thm_Formalism_L2_Pj_CurveLoc_weight_zero_section_mul_inv
import Theorems.hex_25.hex_10.Thm_Formalism_L2_Pj_CurveLoc_phiZ_of_eq
import Theorems.hex_52.hex_e1.Thm_Formalism_L2_Pj_CurveLoc_rzMap_secOf
import Theorems.hex_78.hex_86.Thm_Formalism_L2_Pj_CurveLoc_rzMap_secOf_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveLoc
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {ι : Type} (Ω : ι → Type) [∀ Z, CommRing (Ω Z)] [∀ Z, Algebra B.KO (Ω Z)] (gF : ∀ Z, X.Forms →ₐ[B.KO] Ω Z)
namespace Formalism.L2.Pj.CurveLoc
theorem _root_.solution
    (hsplit : ∀ (Z : ι) (k : Fin N), ∃ g : B.Cusp j wL, gF Z (X.inc wL g) = gF Z (X.inc wL (w k)) ∧
      ∀ Z', Z' ≠ Z → gF Z' (X.inc wL g) = 0)
    (𝔮 : Ideal ↥(Frac0 X la w)) (h𝔮 : 𝔮.IsPrime) (Z Z' : ι)
    (hZ : RingHom.ker (phiZ X la N (Ω Z) (gF Z) w) ≤ 𝔮) (hZ' : RingHom.ker (phiZ X la N (Ω Z') (gF Z') w) ≤ 𝔮) :
    Z = Z' := by
  by_contra hne
  choose g hg using hsplit Z
  have hmem : frac X la w 1 (secOf X la N g) ∈ Frac0 X la w :=
    Algebra.subset_adjoin (frac_mem_Hfr X la w (by rw [add_zero_weight_one_eq]; exact secOf_mem X la N g))
  have h1 : (⟨_, hmem⟩ : ↥(Frac0 X la w)) - 1 ∈ 𝔮 := hZ (by
    rw [RingHom.mem_ker, map_sub, map_one, phiZ_of_eq X la N w (gF Z) _ 1 _ rfl,
      rzMap_secOf X la N (gF Z) g w (fun k => (hg k).1), secOf_self, pow_one, weight_zero_section_mul_inv, sub_self])
  have h2 : (⟨_, hmem⟩ : ↥(Frac0 X la w)) ∈ 𝔮 := hZ' (by
    rw [RingHom.mem_ker, phiZ_of_eq X la N w (gF Z') _ 1 _ rfl, rzMap_secOf_zero X la N (gF Z') g (fun k => (hg k).2 Z' (Ne.symm hne)),
      map_zero, zero_mul])
  have h3 := 𝔮.sub_mem h2 h1
  rw [sub_sub_cancel] at h3
  exact h𝔮.ne_top ((Ideal.eq_top_iff_one _).2 h3)
end Formalism.L2.Pj.CurveLoc
