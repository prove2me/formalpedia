-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Act_C5_j_conj__6f636666d8de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:09:11.365266+00:00
-- url     : https://prove2.me/submissions/c0cd4a64-7991-4f10-ad5b-41ff317e8e96

import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Definitions.hex_ef.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_HomExtensionByZeroOrthDecompRational
import Theorems.hex_43.hex_8c.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_isPad_j
import Theorems.hex_65.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_Kmul
import Theorems.hex_a7.hex_ff.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_Jmul
import Theorems.hex_30.hex_f8.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_isPad_inv
import Theorems.hex_55.hex_be.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_continuous_QQ
import Theorems.hex_12.hex_e8.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_conj_eq
import Theorems.hex_16.hex_e9.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_mem_ratV_iff
import Theorems.hex_bd.hex_7e.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_j_entries_rat
import Theorems.hex_bb.hex_bd.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_cmp_rat
import Theorems.hex_08.hex_a0.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_JC_cmpEquiv_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e3.hex_ed.Thm_PositivityTheory_SiegelWeilFormula_Afc_mem_ratV_iff
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
open JC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (R : RD d) (L : LD d)
variable {R L}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5
theorem _root_.solution (h : Hyp L nb uM nb' w₁ cM δ) (γ' : G2 σ L.Y) :
    ∃ (Λ : ((Fin L.n → AE F E) × (Fin L.n → AE F E)) ≃ₜ+ ((Fin L.n → AE F E) × (Fin L.n → AE F E)))
      (Q : (Fin L.n → AE F E) × (Fin L.n → AE F E) → AF F), Continuous Q ∧
      (∀ b u a, L.j γ' * (sM R L b * cM (u, a)) = sM R L (Λ (b, u)).1 * cM ((Λ (b, u)).2, a + Q (b, u)) * L.j γ') ∧
      (γ' ∈ rat2 σ L.Y → ∀ w, w ∈ (L.ratV.prod L.ratV : AddSubgroup _) ↔ Λ w ∈ (L.ratV.prod L.ratV : AddSubgroup _)) := by
  refine ⟨cmpEquiv L (isPad_j L γ') (isPad_inv L γ') (Kmul L γ') (Jmul L γ'), QQ L δ (inFrame d.b (L.j γ')⁻¹),
    continuous_QQ L δ _, fun b u a => conj_eq h γ' b u a, fun hr w => ?_⟩
  have hK : ∀ r s, inFrame d.b (L.j γ')⁻¹ r s ∈ (inclR (F := F) (E := E) (AF F)).range := fun r s => by
    have := j_entries_rat L (inv_mem hr) r s
    rwa [map_inv] at this
  have hJ : ∀ r s, inFrame d.b (L.j γ') r s ∈ (inclR (F := F) (E := E) (AF F)).range := j_entries_rat L hr
  rw [cmpEquiv_apply, AddSubgroup.mem_prod, AddSubgroup.mem_prod, mem_ratV_iff, mem_ratV_iff, mem_ratV_iff,
    mem_ratV_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact cmp_rat hK h1 h2
  · rintro ⟨h1, h2⟩
    have := cmp_rat hJ h1 h2
    rwa [cmp_cmp (isPad_inv L γ') (Kmul L γ')] at this
end PositivityTheory.SiegelWeilFormula.Act.C5
