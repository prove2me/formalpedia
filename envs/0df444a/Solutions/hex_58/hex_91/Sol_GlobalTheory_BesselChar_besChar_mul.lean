-- Prove2me | solution 1 for GlobalTheory.BesselChar.besChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:12:34.807828+00:00
-- url     : https://prove2.me/submissions/b56b48e9-a6ab-4cfd-8e39-5d20a3162ad9

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_BesselChar_mul_cols
import Theorems.hex_d1.hex_49.Thm_GlobalTheory_BesselChar_mul_vec
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_BesselChar_superSum_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_71.hex_a1.Thm_GlobalTheory_BesselChar_besChar_eq
import Theorems.hex_05.hex_5c.Thm_GlobalTheory_BesselChar_exists_coords
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.BesselChar
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (g h : GA D B) (hg : g ∈ NFlag B d.e)
    (hh : h ∈ NFlag B d.e) : besChar ψ d (g * h) = besChar ψ d g * besChar ψ d h := by
  obtain ⟨T, b, hT, h1, h2⟩ := exists_coords d g hg
  obtain ⟨T', b', hT', h1', h2'⟩ := exists_coords d h hh
  rw [besChar_eq ψ d g T b h1 h2, besChar_eq ψ d h T' b' h1' h2',
    besChar_eq ψ d (g * h) (T + T' + T * T') (b + b' + T *ᵥ b') (by rw [mt_mul]; exact mul_cols h1 h1')
      (by rw [mt_mul]; exact mul_vec h1 h2 h2'),
    superSum_mul _ hT hT', map_add, AddChar.map_add_eq_mul]
end GlobalTheory.BesselChar
