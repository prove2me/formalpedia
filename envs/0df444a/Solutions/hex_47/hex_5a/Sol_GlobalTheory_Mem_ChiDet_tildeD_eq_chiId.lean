-- Prove2me | solution 1 for GlobalTheory.Mem.ChiDet.tildeD_eq_chiId
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:47.539067+00:00
-- url     : https://prove2.me/submissions/cebf21ed-f40f-41c8-b703-715585560745

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_c8.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubStdL
import Theorems.hex_81.hex_30.Thm_GlobalTheory_Mem_ChiDet_detId_stdL
import Theorems.hex_31.hex_5b.Thm_GlobalTheory_Mem_ChiDet_ordSub_detSub_stdL
import Theorems.hex_2e.hex_ec.Thm_GlobalTheory_Mem_ChiLaws_chi_laws
import Theorems.hex_1e.hex_17.Thm_GlobalTheory_Mem_Chr_ordSub_detSub_lattice
import Theorems.hex_26.hex_0d.Thm_GlobalTheory_Mem_Chr_tildeD_mk
import Theorems.hex_24.hex_e4.Thm_GlobalTheory_Mem_KerDet_finPartI_localIdele
import Theorems.hex_9e.hex_74.Thm_GlobalTheory_Mem_KerDet_kernel_open_and_factor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ChiDet
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
theorem solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (χ : HChar H.E), IsChiPsi H χ → ∀ (N : ℕ) (M : Submodule (𝓞 H.E) (Fin N → H.E)), Submodule.IsLattice H.E M → ∀ x : DtT H, (QuotientGroup.mk x : DtT H ⧸ UOT H) = relDetT H N (Th.stdL H N) M → ((tildeD H χ x : ℂˣ) : ℂ) = chiId χ (Th.detId H (Th.stdL H N) M) := by
  intro R H χ hχ N M hM x hx
  have hK : KD H ≤ (χ.1.comp (finPartI H.E)).ker :=
    (KerDet.kernel_open_and_factor R H).2.2.2 χ hχ.triv (fun v y hy _ => hχ.unr v y hy) fun v _ => hχ.unr v
  have hU := (ChiLaws.chi_laws R H χ hχ).1
  have hfin := (ordSub_detSub_lattice H.E N M hM.fg hM.span_eq_top).1
  unfold relDetT at hx
  have h1 := hU _ (QuotientGroup.eq.1 hx)
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [h1, tildeD_mk H hK, detId_stdL]
  unfold chiId
  congr 1
  simp only [ordSub_detSub_stdL, sub_zero]
  have h2 : Function.HasFiniteMulSupport fun w : HeightOneSpectrum (𝓞 H.E) =>
      localIdele H.E w (atFin w (unif w)) ^ (ordSub w (detSub M)).toNat := by
    refine hfin.subset fun w hw h0 => hw ?_
    simp only [h0, Int.toNat_zero, pow_zero]
  refine ((χ.1.comp (finPartI H.E)).map_finprod h2).trans (finprod_congr fun w => ?_)
  rw [map_pow, MonoidHom.comp_apply, KerDet.finPartI_localIdele]
  rfl
