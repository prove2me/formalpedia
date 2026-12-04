-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.C3.Fl.exists_iwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:33:04.363356+00:00
-- url     : https://prove2.me/submissions/648f7a6a-2666-4219-9649-9b8def9466c2

import Definitions.hex_0f.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_AwayPartMulIotaWPart
import Definitions.hex_43.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsUpperUnitaryComplex
import Definitions.hex_2e.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_IwasawaCompletion_ExistsIwasawaLeft
import Theorems.hex_4f.hex_40.Thm_PositivityTheory_Rg_Rs_C3_Fl_infGL_leviEmb
import Theorems.hex_86.hex_50.Thm_PositivityTheory_Rg_Rs_C3_Fl_infGL_mem_unipRad
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_7a.Thm_GlobalTheory_SmGL_exists_levi_mul_unip
import Theorems.hex_6f.hex_51.Thm_PositivityTheory_Rg_Rs_C3_Fl_exists_borel_unitary
import Theorems.hex_4c.hex_4d.Thm_PositivityTheory_Rg_Rs_C3_Fl_mem_parab_of_upper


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
namespace PositivityTheory.Rg.Rs.C3.Fl
theorem _root_.solution (g : GA E N) :
    ∃ (m : ∀ i, GA E (n i)) (u : GA E N) (k : Kinf E N) (g0 : GL (Fin N) (Af E)),
      u ∈ unipRad (Ad E) (stdBlocks n h) ∧
        g = leviEmb (Ad E) (stdBlocks n h) m * u * (infGL E N (Unitary.toUnits k) * finGL E N g0) := by
  obtain ⟨b, k, hb, hy⟩ := exists_borel_unitary (GeneralLinearGroup.map (pInf E) g)
  have hbp : b ∈ parab (Cinf E) (stdBlocks n h) := mem_parab_of_upper _ h hb
  obtain ⟨u, hu, hbu⟩ := exists_levi_mul_unip (Cinf E) (stdBlocks n h) ⟨b, hbp⟩
  generalize leviProj (Cinf E) (stdBlocks n h) ⟨b, hbp⟩ = L at hbu
  change b = _ at hbu
  refine ⟨fun i => infGL E (n i) (L i), infGL E N u, k, GeneralLinearGroup.map (pFin E) g,
    infGL_mem_unipRad h hu, ?_⟩
  conv_lhs => rw [← infGL_mul_finGL g, hy, hbu]
  rw [map_mul, map_mul, infGL_leviEmb, mul_assoc]
end PositivityTheory.Rg.Rs.C3.Fl
