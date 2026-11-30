-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.PrimDecomp.N_mem_wtSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:33.923144+00:00
-- url     : https://prove2.me/submissions/df6743f0-0f3b-40cd-b195-cec78f99d8ce

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedTopWeightStrand
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_60.hex_d5.Thm_GlobalTheory_WeilDeligne_WDRep_map_N_eigenspace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
noncomputable section
open TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.WeilDeligne.PrimDecomp
theorem _root_.solution (a : WDRep h V) {d : ℤ} {v : V} (hv : v ∈ wtSpace a d) :
    a.N v ∈ wtSpace a (d + 2) := by
  have hq : (1 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast one_lt_normV w
  have hq0 := zero_lt_one.trans hq
  suffices H : wtSpace a d ≤ Submodule.comap a.N (wtSpace a (d + 2)) from H hv
  refine iSup₂_le fun α hα v hv => Submodule.mem_iSup_of_mem _
    (Submodule.mem_iSup_of_mem ?_ (a.map_N_eigenspace deg_frob hv))
  rw [norm_mul, hα, Complex.norm_natCast, show (((d + 2 : ℤ) : ℝ) / 2) = 1 + (d : ℝ) / 2 by
    push_cast; ring, Real.rpow_add hq0, Real.rpow_one]
end GlobalTheory.WeilDeligne.PrimDecomp
