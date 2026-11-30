-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.KsphC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:07:43.418016+00:00
-- url     : https://prove2.me/submissions/e3932c89-44f7-4c40-b502-d4530a6f526d

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Theorems.hex_c0.hex_7c.Thm_GlobalTheory_AutFunCompare_mem_hypOff_iff
import Theorems.hex_93.hex_08.Thm_GlobalTheory_AutFunCompare_GfC_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_dc.hex_01.Thm_GlobalTheory_AutFunCompare_ofFin_projFin
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_AutFunCompare_projFin_ofFin
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_AutFunCompare_projInf_ofFin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
variable {D : D7} (V : HSp D)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    KsphC V S = ((hypOff D.sp.cm V S).map (ofFin D.sp.cm V) : Set _) := by
  have key : ∀ h : Formalism.L2.Theta.GA D V, h ∈ KsphC V S ↔ h ∈ finPts D.sp.cm V ∧
      IndefiniteRowSideFullHecke.AdelicUnitaryGroups.projFin D.sp.cm V h ∈ hypOff D.sp.cm V S := fun h => by
    rw [mem_hypOff_iff, ← GfC_eq]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun v _ =>
      ⟨fun e => Subtype.ext (Units.ext e), fun e => congrArg (·.1.1) e⟩))
  ext h
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, ofFin_projFin _ _ h1⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨projInf_ofFin _ _ k, (projFin_ofFin D.sp.cm V k).symm ▸ hk⟩
end GlobalTheory.AutFunCompare
