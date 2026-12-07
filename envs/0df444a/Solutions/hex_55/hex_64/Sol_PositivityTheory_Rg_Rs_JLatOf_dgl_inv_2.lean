-- Prove2me | solution 2 for PositivityTheory.Rg.Rs.JLatOf.dgl_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T12:07:36.134872+00:00
-- url     : https://prove2.me/submissions/35cc2377-6453-43b7-bd1d-00a61e8ae1f0

import Definitions.hex_34.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_LatticeHeightZeroEq
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_9c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_LatticeReduction_RedApplyCongr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Module
open Formalism.UG Formalism.UG.P
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JLatOf
open PositivityTheory.Rg.Rs
theorem solution {L : Type} [Field L] {N : ℕ} (f : Fin N → L) (hf : ∀ i, f i ≠ 0) :
    (dgl f hf)⁻¹ = dgl (fun i => (f i)⁻¹) (fun i => inv_ne_zero (hf i)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
