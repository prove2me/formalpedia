-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.gram_basC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:40:33.767592+00:00
-- url     : https://prove2.me/submissions/429fc0c8-3d07-4736-9d50-76eb21b15715

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Theorems.hex_5b.hex_5a.Thm_Formalism_L2_Fam_ThC_basC_gram
import Theorems.hex_c2.hex_ca.Thm_Formalism_L2_Fam_ThC_basC_orth
import Theorems.hex_d6.hex_10.Thm_Formalism_L2_Fam_ThC_lenAt_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (τ : D.what₂.Tau) :
    ((basC V).map (tauE D τ))ᴴ * gramAt D V τ * (basC V).map (tauE D τ) =
      Matrix.diagonal fun i => (lenAt V τ i : ℂ) := by
  ext i j
  have e : ((basC V).map (tauE D τ))ᴴ * gramAt D V τ * (basC V).map (tauE D τ) =
      (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (basC V) * V.gram * basC V).map (tauE D τ) := by
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 2
    ext a b
    show starRingEnd ℂ (tauE D τ (basC V b a)) = tauE D τ (star (basC V b a))
    exact (emb_star _ _).symm
  rw [e, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rw [basC_gram, lenAt_eq]
  · rw [basC_orth V i j h, map_zero]
end Formalism.L2.Fam.ThC
