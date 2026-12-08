-- Prove2me | solution 3 for GroundTheory.Automorphic.GodementSection.awayPart_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:06.604496+00:00
-- url     : https://prove2.me/submissions/35fbaaa8-2bf6-4b6b-a976-c6e0bafe4038

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
theorem solution (S : Finset (HeightOneSpectrum (𝓞 K))) (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    awayPart S b = b * (partAt S b)⁻¹ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold awayPart; try unfold partAt; first | rfl | simp_all | ring | omega | grind | aesop)
