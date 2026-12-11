-- Prove2me | solution 1 for GlobalTheory.DatTransport.aaOf_le_locP_seamP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T21:01:27.7015+00:00
-- url     : https://prove2.me/submissions/fc40986e-b227-4913-a40c-6b1855370506

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_cb.hex_70.Thm_GlobalTheory_TwU_mem_seamP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {D : D7} {X : Fields} (s : Seam D X)
namespace GlobalTheory.DatTransport
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (Q : HeightOneSpectrum (𝓞 X.E))
    (h : Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Submodule.span (𝓞 X.E) {r | ∃ c ∈ cc, ∃ t ∈ D.host.AA0,
      r = s.iE.symm ((((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * t)}) = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (1 : Submodule (𝓞 X.E) X.E)) :
    Formalism.L2.PairingIndexBounds.F.aaOf D cc ≤ Formalism.HermitianLatticesTheory.localization₂ (seamP s Q).asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  unfold Formalism.L2.PairingIndexBounds.F.aaOf
  rw [Submodule.span_le]
  rintro _ ⟨c, hc, t, ht, rfl⟩
  have h1 : s.iE.symm ((((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * t) ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (1 : Submodule (𝓞 X.E) X.E) := by
    rw [← h]
    exact ⟨1, Q.asIdeal.primeCompl.one_mem, by rw [one_smul]; exact Submodule.subset_span ⟨c, hc, t, ht, rfl⟩⟩
  obtain ⟨u, hu, hu1⟩ := h1
  obtain ⟨o, ho⟩ := Submodule.mem_one.1 hu1
  refine ⟨RingOfIntegers.mapRingEquiv s.iE u, fun hh => hu ((mem_seamP s Q u).1 hh), ?_⟩
  refine Submodule.mem_one.2 ⟨RingOfIntegers.mapRingEquiv s.iE o, ?_⟩
  rw [Algebra.smul_def] at ho ⊢
  have e1 := congrArg s.iE ho
  rw [map_mul, RingEquiv.apply_symm_apply] at e1
  exact e1
end GlobalTheory.DatTransport
