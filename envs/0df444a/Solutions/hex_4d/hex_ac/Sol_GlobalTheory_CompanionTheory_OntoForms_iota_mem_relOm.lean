-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.iota_mem_relOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:48.734916+00:00
-- url     : https://prove2.me/submissions/d989b57b-ec6a-4f71-b583-879b1bed55f6

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_79.hex_f4.Thm_GlobalTheory_CompanionTheory_OntoForms_ker_le
import Theorems.hex_e1.hex_b1.Thm_GlobalTheory_CompanionTheory_OntoForms_smul_mem_relOm
import Theorems.hex_8d.hex_7b.Thm_GlobalTheory_CompanionTheory_OntoForms_iota_mem_relOm_of_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution {B : Type} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    (hs : Function.Surjective (algebraMap A B)) (I : Ideal A)
    (hI : ∀ c, algebraMap A B c = 0 → c ∈ I) (v : Fin a → Ω[A⁄K]) (k : Fin a)
    (hv : KaehlerDifferential.map K K A B (v k) = 0) : ιMulti A a v ∈ relOm K I a := by
  have hle := ker_le K A B hs
    ((relOm K I a).comap ((ιMulti A a (M := Ω[A⁄K])).toMultilinearMap.toLinearMap v k))
    (fun i hi => iota_mem_relOm_of_D I (hI i hi) k _ (by simp))
    (fun c hc w => by
      simp only [Submodule.mem_comap, map_smul]
      exact smul_mem_relOm I (hI c hc) _)
  have h := hle (LinearMap.mem_ker.mpr hv)
  simpa using h
end GlobalTheory.CompanionTheory.OntoForms
