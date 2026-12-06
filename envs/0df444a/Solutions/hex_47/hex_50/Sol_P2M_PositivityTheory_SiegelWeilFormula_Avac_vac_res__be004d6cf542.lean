-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_res__be004d6cf542
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:15.977984+00:00
-- url     : https://prove2.me/submissions/844636ba-5d87-44a5-9554-17c104492817

import Definitions.hex_38.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_VacCut
import Definitions.hex_92.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_FrameLin
import Definitions.hex_57.hex_30.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ContinuousIns
import Theorems.hex_03.hex_05.Thm_PositivityTheory_SiegelWeilFormula_Avac_ext_sub
import Theorems.hex_28.hex_d7.Thm_PositivityTheory_SiegelWeilFormula_Avac_res_vac
import Theorems.hex_d3.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_Avac_vac_le_fock
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
theorem solution (hT : TAll) (hF : FockMem) (R : RD d) (R' : RD L.sd) :
    ∀ Φ ∈ d.sch, d.T Φ ∈ R.vac → ∃ Φ', L.IsRes Φ Φ' ∧ L.sd.T Φ' ∈ R'.vac := by
  intro Φ hΦ hv
  have h1 : resL L (d.T Φ) ∈ R'.vac := res_vac L R R' hv
  have h2 : resL L (d.T Φ) ∈ L.sd.schM := (hF F E σ L.sd R').1 (vac_le_fock R' h1)
  obtain ⟨Φ', hΦ', e⟩ := (hT.1 F E σ L.sd).2.1 _ h2
  refine ⟨Φ', ⟨hΦ', fun X hX => ?_⟩, e ▸ h1⟩
  rw [e]
  show d.T Φ (ext L (X.submatrix id L.em)) = d.T Φ X
  rw [ext_sub L X hX]
