-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.exists_chart_of_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:28.727254+00:00
-- url     : https://prove2.me/submissions/28960ed3-6680-466d-a2f7-3d3174acf98f

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartLiftLocalPoints
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (N : ℕ) (q : PrimeSpectrum R) (c : PreChart G N q) (B : Type) [CommRing B] [IsLocalRing B] [Algebra R B] (x : Tors G N B), Set.range (torsMap (IsScalarTower.toAlgHom R B (IsLocalRing.ResidueField B)) x).1.left ⊆ c.W → ∃ ψ : c.C →ₐ[R] B, torsMap ψ c.j = x := by
  intro R _ G _ _ N q c B _ _ _ x h
  have hx : Set.range x.1.left ⊆ c.W := by
    rintro _ ⟨y, rfl⟩
    have h1 : x.1.left (IsLocalRing.closedPoint B) ∈ c.W := by
      have h2 := h ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField B), rfl⟩
      have h3 : (spOver (IsScalarTower.toAlgHom R B (IsLocalRing.ResidueField B))).left
          (IsLocalRing.closedPoint (IsLocalRing.ResidueField B)) = IsLocalRing.closedPoint B :=
        IsLocalRing.comap_closedPoint (IsLocalRing.residue B)
      rw [← h3]
      exact h2
    have h4 : x.1.left y ⤳ x.1.left (IsLocalRing.closedPoint B) :=
      (IsLocalRing.specializes_closedPoint y).map x.1.left.continuous
    exact h4.mem_open c.W.isOpen h1
  obtain ⟨ψ, -, hψ⟩ := (c.bij B).surjOn hx
  exact ⟨ψ, hψ⟩
end GlobalTheory.GroupBplus.Aff
