-- Prove2me | solution 1 for Formalism.L2.G.Model.key_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:52:01.951986+00:00
-- url     : https://prove2.me/submissions/c8480d17-b4c2-4c21-bd26-4f521f6d3237

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_18.hex_d9.Thm_Formalism_L2_G_Model_Aa_inv_mul
import Theorems.hex_6f.hex_32.Thm_Formalism_L2_G_Model_Aa_mul_inv
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
import Theorems.hex_a5.hex_8e.Thm_Formalism_L2_G_Model_mem_tens_nabla

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
theorem solution (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (vec : S → Bool) (d : S → ℕ) (h M : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf)
    (hM : ∀ s, IsUnit (M s).det) (c : Kf) (F : MvPolynomial (S × Fin (m + 1)) Kf) (hF : F ∈ Pol Kf (m + 1) d) :
    (∃ y ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (M s)),
      Th0 Kf m vec (Lin (fun s => Aa (vec s) (h s)⁻¹) F) = c • y) ↔
    ∃ G ∈ Pol O (m + 1) d, Lin (fun s => Aa (vec s) (h s)⁻¹ * Aa (vec s) (M s)) F =
      c • map (algebraMap O Kf) G := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨G, hG, rfl⟩ := (mem_tens_nabla O Kf m hm vec d M hM y).1 hy
    refine ⟨G, hG, ?_⟩
    rw [← map_smul, ← map_smul] at hxy
    have h1 := Th0_inj Kf m hm vec d _ _ (Lin_Pol _ _ hF)
      (Lin_Pol _ _ (Submodule.smul_mem _ c (map_Pol _ G hG))) hxy
    have h2 := congrArg (Lin (fun s => Aa (vec s) (M s))) h1
    rw [Lin_comp, Lin_comp] at h2
    rw [h2]
    simp only [Aa_inv_mul _ _ (hM _)]
    rw [Lin_one]
  · rintro ⟨G, hG, hFG⟩
    refine ⟨_, (mem_tens_nabla O Kf m hm vec d M hM _).2 ⟨G, hG, rfl⟩, ?_⟩
    have this : (fun s => Aa (vec s) (h s)⁻¹ * Aa (vec s) (M s) * Aa (vec s) (M s)⁻¹) =
        fun s => Aa (vec s) (h s)⁻¹ := by
      funext s
      rw [Matrix.mul_assoc, Aa_mul_inv _ _ (hM s), Matrix.mul_one]
    rw [← map_smul, ← map_smul, ← hFG, Lin_comp, this]
