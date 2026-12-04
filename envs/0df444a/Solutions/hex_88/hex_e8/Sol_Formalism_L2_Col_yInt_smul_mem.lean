-- Prove2me | solution 1 for Formalism.L2.Col.yInt_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:50.1739+00:00
-- url     : https://prove2.me/submissions/2b082394-e1a2-4d7d-97a8-aa7a6a897626

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {a : E} (ha : IntAt P a) {x : Sp E n}
    (hx : x ∈ localization₂ P.asIdeal N) : a • x ∈ localization₂ P.asIdeal N := by
  obtain ⟨r, s, hs, hrs⟩ := ha
  have hx' : ∃ t ∈ P.asIdeal.primeCompl, t • x ∈ N := hx
  obtain ⟨t, ht, htx⟩ := hx'
  show ∃ t ∈ P.asIdeal.primeCompl, t • (a • x) ∈ N
  refine ⟨s * t, P.asIdeal.primeCompl.mul_mem hs ht, ?_⟩
  have e : (s * t) • (a • x) = r • (t • x) := by
    rw [← algebraMap_smul E (s * t), smul_smul, ← algebraMap_smul E r, ← algebraMap_smul E t, smul_smul]
    congr 1
    rw [map_mul]
    linear_combination (algebraMap (𝓞 E) E t) * hrs
  rw [e]
  exact N.smul_mem r htx
end Formalism.L2.Col
