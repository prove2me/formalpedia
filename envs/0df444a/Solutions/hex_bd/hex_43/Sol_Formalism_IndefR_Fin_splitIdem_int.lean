-- Prove2me | solution 1 for Formalism.IndefR.Fin.splitIdem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:40:28.036045+00:00
-- url     : https://prove2.me/submissions/64793876-107b-4184-9dd8-b1b2600e5575

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_0e.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplit
import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Theorems.hex_11.hex_6d.Thm_Formalism_IndefR_Fin_split_emb
import Theorems.hex_bb.hex_5e.Thm_Formalism_IndefR_Fin_plOf_split
import Theorems.hex_b0.hex_33.Thm_Formalism_IndefR_Fin_cF_int
import Theorems.hex_00.hex_fa.Thm_Formalism_IndefR_Fin_finPart_cA
import Theorems.hex_3a.hex_62.Thm_Formalism_IndefR_Fin_idemAt_int
import Theorems.hex_36.hex_c9.Thm_Formalism_IndefR_Fin_idem_class
import Theorems.hex_5b.hex_a3.Thm_Formalism_IndefR_Fin_idem_data
import Theorems.hex_a3.hex_3f.Thm_Formalism_IndefR_Fin_placeIdem_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7}
set_option maxHeartbeats 1600000
namespace Formalism.IndefR.Fin
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) : finPart D e ∈ intAE D := by
  obtain ⟨h1, h2, w, ε, hpl, hsε⟩ := he
  rw [placeIdem_eq hpl] at hsε
  change e + cA D e = phiE w 1 at hsε
  obtain ⟨s, ι, hs, hι⟩ := split_emb h1 h2 hsε
  have hsp := plOf_split ι s hs hι
  have hle : w.asIdeal ≤ (belowPl (plOf ι)).asIdeal := fun f hf => algebraMap_mem_valIdeal ι hf
  have hbel : belowPl (plOf ι) = w :=
    (HeightOneSpectrum.ext (w.isMaximal.eq_of_le (belowPl (plOf ι)).isPrime.ne_top hle)).symm
  rw [← hbel] at hsε
  obtain ⟨e₀, ι₀, he₀, -, hs₀, hz, hκ⟩ := idem_data (plOf ι) hsp (belowPl (plOf ι)) rfl
  rcases idem_class (plOf ι) hsp e₀ ι₀ hs₀ hz hκ he₀.1.1 he₀.1.2.1 e h1 h2 hsε with h | h
  · rw [h]; exact idemAt_int he₀
  · rw [h, finPart_cA]; exact cF_int (idemAt_int he₀)
end Formalism.IndefR.Fin
