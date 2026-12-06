-- Prove2me | solution 2 for GlobalTheory.PlaceOrbit.good_twF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:42.503369+00:00
-- url     : https://prove2.me/submissions/bd43aecf-f1e1-4bff-8090-06eb3e3a4949

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_PlaceOrbit_mem_plc
import Theorems.hex_68.hex_39.Thm_GlobalTheory_PlaceOrbit_good_plc
import Theorems.hex_92.hex_60.Thm_GlobalTheory_PlaceOrbit_good_approx
import Theorems.hex_65.hex_1a.Thm_GlobalTheory_PlaceOrbit_mem_plc_tw_cc
import Theorems.hex_4d.hex_b8.Thm_GlobalTheory_PlaceOrbit_conj_conj
import Theorems.hex_79.hex_95.Thm_GlobalTheory_PlaceOrbit_exists_real
import Theorems.hex_80.hex_76.Thm_GlobalTheory_PlaceOrbit_good_tw
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_PlaceOrbit_plc_ne_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_GO_EighthRoots_conj_conj
import Theorems.hex_99.hex_98.Thm_GlobalTheory_GO_PlWitt_Ov_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} {H : Host R} {p n : ℕ} [hp : Fact p.Prime] {h : R.MA}
variable (hun : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → Algebra.IsUnramifiedAt ℤ Q.asIdeal)
  (hfr : ∀ Q : HeightOneSpectrum (𝓞 H.E), (p : 𝓞 H.E) ∈ Q.asIdeal → ∀ σ : H.E ≃ₐ[ℚ] H.E, IsArithFrobAt ℤ σ Q.asIdeal →
    σ = H.sigmaOf (c0, h))
  (h2 : 2 ≤ orderOf h) (he : Even (orderOf h))
variable {Q₀ : HeightOneSpectrum (𝓞 H.E)} {i : H.E →+* Qn p n} (hi : Good Q₀ i) (hn : n ≠ 0)
include hun hfr he hi hn
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution (g : R.GG) : Good (plc (twF H i g)) (twF H i g) :=
  good_plc fun y => by
    obtain ⟨x, z, hz, e⟩ := good_approx (good_tw hi g) y
    have hco : (plc (tw H i g)).asIdeal ⊔ (plc (tw H i (g * R.cc))).asIdeal = ⊤ :=
      (plc _).isMaximal.coprime_of_ne (plc _).isMaximal fun e =>
        plc_ne_conj hun hfr he hi hn g (HeightOneSpectrum.ext e.symm)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hco ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨t, ht⟩ := exists_real (b + H.conj • b) (by rw [smul_add, conj_conj, add_comm])
    obtain ⟨u, hu, eu⟩ := (mem_plc _ _).1 (sub_mem ((mem_plc_tw_cc i g b).1 hb) ha)
    refine ⟨t, z + u, add_mem hz hu, ?_⟩
    rw [← add_assoc, map_add, e, eu, ← map_add]
    have : x + (H.conj • b - a) = algebraMap (𝓞 H.F) (𝓞 H.E) t := by rw [ht, ← hab]; ring
    exact congrArg (fun y : 𝓞 H.E => tw H i g (y : H.E)) this
end GlobalTheory.PlaceOrbit
