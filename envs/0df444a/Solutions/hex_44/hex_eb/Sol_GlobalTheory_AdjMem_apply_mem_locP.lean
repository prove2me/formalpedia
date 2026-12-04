-- Prove2me | solution 1 for GlobalTheory.AdjMem.apply_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:20:23.287965+00:00
-- url     : https://prove2.me/submissions/6834ac29-0632-4048-a1d5-e4f50f761091

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
  GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.AdjMem
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
namespace GlobalTheory.AdjMem
theorem _root_.solution {AA : Submodule (𝓞 E) E} {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)}
    {Q : HeightOneSpectrum (𝓞 E)} (hA : localization₂ Q.asIdeal AA = localization₂ Q.asIdeal (1 : Submodule (𝓞 E) E))
    {x : HomE E a b} (hx : x ∈ perO AA N N') {v : Sp E a} (hv : v ∈ localization₂ Q.asIdeal N) : x v ∈ localization₂ Q.asIdeal N' := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, x', hx', rfl⟩ := hz
    obtain ⟨s, hs, hsv⟩ := (mem_locP _ _ _).1 hv
    obtain ⟨t, ht, htr⟩ := (mem_locP _ _ _).1 (hA ▸ le_locP Q AA hr)
    obtain ⟨c, hc⟩ := Submodule.mem_one.1 htr
    refine (mem_locP _ _ _).2 ⟨t * s, fun hm => (Q.isPrime.mem_or_mem hm).elim ht hs, ?_⟩
    have h1 := N'.smul_mem c (hx' _ hsv)
    have e : (t * s) • (r • x') v = c • x' (s • v) := by
      rw [← algebraMap_smul E c, hc, ← algebraMap_smul E s v, map_smul, LinearMap.smul_apply, ← algebraMap_smul E (t * s),
        smul_smul, smul_smul, map_mul, Algebra.smul_def t r]
      congr 1
      ring
    rw [e]
    exact h1
  | zero => exact zero_mem _
  | add x x' _ _ h h' => exact add_mem h h'
  | smul c x _ h => exact Submodule.smul_mem _ c h
end GlobalTheory.AdjMem
