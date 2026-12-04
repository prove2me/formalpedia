-- Prove2me | solution 1 for GlobalTheory.BesselChar.besChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:27:12.68849+00:00
-- url     : https://prove2.me/submissions/27f40840-515f-42fc-8557-a1fcde5f347c

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_59.hex_dd.Thm_GlobalTheory_BesselChar_exists_leftInv
import Theorems.hex_63.hex_10.Thm_GlobalTheory_BesselChar_coordSum_eq
import Theorems.hex_fb.hex_01.Thm_GlobalTheory_BesselChar_map_leftInv
import Theorems.hex_8c.hex_40.Thm_GlobalTheory_BesselChar_subOne_vec
import Theorems.hex_06.hex_b7.Thm_GlobalTheory_BesselChar_subOne_cols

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
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A B ι) (g : GA D B)
    (T : Matrix (Fin d.ρ) (Fin d.ρ) (AE D)) (b : Fin d.ρ → AE D)
    (hT : Formalism.L2.Theta.mt B g *ₘ d.e.map (incA D) = d.e.map (incA D) + d.e.map (incA D) *ₘ T)
    (hb : Formalism.L2.Theta.mt B g *ᵥ ratV d.z = ratV d.z + d.e.map (incA D) *ᵥ b) :
    besChar ψ d g = ψ (Algebra.trace (AF D.host.F) (AE D) (superSum (fun i => incA D (d.c i)) T b)) := by
  obtain ⟨L, hL⟩ := exists_leftInv d.e d.e_iso.1
  have hL' := map_leftInv (incA D) hL
  have hex : ∃ v, IsBesVal ψ d g v :=
    ⟨_, fun i j => T j i, b, (subOne_cols B d.e g (fun i j => T j i)).2 hT, (subOne_vec B g _ _).2 hb, rfl⟩
  unfold besChar
  rw [dif_pos hex]
  obtain ⟨a, b', h1, h2, h3⟩ := hex.choose_spec
  have e1 := (subOne_cols B d.e g a).1 h1
  have e2 := (subOne_vec B g _ _).1 h2
  rw [h3, ← coordSum_eq _ hL' hT hb, coordSum_eq _ hL' e1 e2]
  rfl
end GlobalTheory.BesselChar
