-- Prove2me | solution 1 for GlobalTheory.OrbFinAf.cptInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:17:51.332832+00:00
-- url     : https://prove2.me/submissions/a58746df-aedf-4f60-a208-b5ce5ce0b9c3

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegral
import Theorems.hex_0a.hex_d5.Thm_GlobalTheory_OrbFinAf_eventually_int_of_isCompact
import Theorems.hex_1a.hex_28.Thm_GlobalTheory_OrbFinAf_repr_map_eval
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf
namespace GlobalTheory.OrbFinAf
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (Ω : Set G.GAf), IsCompact Ω →
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), piV G v '' Ω ⊆ IntV G v := by
  intro p _ G Ω hΩ
  letI : TopologicalSpace (AfP p ⊗[ℚ] G.C) := moduleTopology (AfP p) (AfP p ⊗[ℚ] G.C)
  haveI : IsModuleTopology (AfP p) (AfP p ⊗[ℚ] G.C) := ⟨rfl⟩
  set bA := Algebra.TensorProduct.basis (AfP p) (Module.finBasis ℚ G.C) with hbA
  have hrep : ∀ i, Continuous (fun y : AfP p ⊗[ℚ] G.C => bA.repr y i) := fun i => by
    have := IsModuleTopology.continuous_of_linearMap (R := AfP p) (bA.coord i)
    exact this
  have hg1 : Continuous (fun g : G.GAf => (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C)) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have hg2 : Continuous (fun g : G.GAf => ((((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1)⁻¹ : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C)) :=
    Units.continuous_coe_inv.comp (continuous_fst.comp continuous_subtype_val)
  have hg3 : Continuous (fun g : G.GAf => (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p)) :=
    Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)
  have hg4 : Continuous (fun g : G.GAf => ((((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2)⁻¹ : (AfP p)ˣ) : AfP p)) :=
    Units.continuous_coe_inv.comp (continuous_snd.comp continuous_subtype_val)
  have h1 := Filter.eventually_all.2 fun i => eventually_int_of_isCompact _ (hΩ.image ((hrep i).comp hg1))
  have h2 := Filter.eventually_all.2 fun i => eventually_int_of_isCompact _ (hΩ.image ((hrep i).comp hg2))
  have h3 := eventually_int_of_isCompact _ (hΩ.image hg3)
  have h4 := eventually_int_of_isCompact _ (hΩ.image hg4)
  filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have e : ((((piV G v g : Gv G v) : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1 : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) =
        Algebra.TensorProduct.map (AfP.eval v) (AlgHom.id ℚ G.C)
          (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C) := rfl
    rw [e, repr_map_eval]
    exact hv1 i _ ⟨g, hg, rfl⟩
  · have e : (((((piV G v g : Gv G v) : (Qv v ⊗[ℚ] G.C)ˣ × (Qv v)ˣ).1)⁻¹ : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) =
        Algebra.TensorProduct.map (AfP.eval v) (AlgHom.id ℚ G.C)
          ((((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1)⁻¹ : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C) := rfl
    rw [e, repr_map_eval]
    exact hv2 i _ ⟨g, hg, rfl⟩
  · exact hv3 _ ⟨g, hg, rfl⟩
  · exact hv4 _ ⟨g, hg, rfl⟩
end GlobalTheory.OrbFinAf
