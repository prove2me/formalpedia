-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.infGL_leviEmb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:22:41.795427+00:00
-- url     : https://prove2.me/submissions/c8a4c6c8-3ca4-4c18-8bd3-ee2e2360f73b

import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Definitions.hex_43.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsUpperUnitaryComplex
import Definitions.hex_2e.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsIwasawaLeft
import Theorems.hex_ca.hex_af.Thm_PositivityTheory_Rg_Rs_C3_Fl_cornerGL_leviEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.C3 PositivityTheory.Rg.Rs.C3.Fl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N c : ℕ} {n : Fin c → ℕ} (h : ∑ i, n i = N)
theorem solution (m : ∀ i, GL (Fin (n i)) (Cinf E)) :
    infGL E N (leviEmb (Cinf E) (stdBlocks n h) m) = leviEmb (Ad E) (stdBlocks n h) fun i => infGL E (n i) (m i) := by
  exact cornerGL_leviEmb _ _ m
