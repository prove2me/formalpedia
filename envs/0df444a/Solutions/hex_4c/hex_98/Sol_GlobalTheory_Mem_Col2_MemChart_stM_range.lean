-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.stM_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:06.126741+00:00
-- url     : https://prove2.me/submissions/aa2d6655-a128-485f-942c-80bda8ba8466

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_2b.hex_df.Thm_GlobalTheory_Mem_Col2_MemChart_bar_ya_eq_iff
import Theorems.hex_9a.hex_01.Thm_GlobalTheory_Mem_Col2_MemChart_mem_chG
import Theorems.hex_32.hex_76.Thm_GlobalTheory_Mem_Col2_MemChart_ya_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n} {β : Type} [Fintype β] [DecidableEq β]
  (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q) (p₀ : DecoF X.E n ST SG Q → Prop) (pref : β → PtY ST SG Q y → Prop)
variable [NeZero n] (hinj : ∀ q q' : PtY ST SG Q y, q.1.1.deco = q'.1.1.deco → bar q = bar q' → q = q')
include hinj
omit [NeZero n]
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution (c : (stR Λ Θ p₀ pref).Cl) (b : β) (hb : c.1 = b) (C : ∀ w : SG, Set (Fin n → 𝓞 X.E ⧸ w.1.asIdeal))
    (hC : bar (rp Λ Θ p₀ pref c) = C) (γ : GL (Fin n) X.E) :
    γ ∈ (stM Λ Θ p₀ pref c).range ↔ ∃ g : UF X.E n × chG (Λ b) C, ufGL X.E n g.1 = γ ∧
      g • (rp Λ Θ p₀ pref c).1.1.deco = (rp Λ Θ p₀ pref c).1.1.deco := by
  subst hb hC
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    replace hg : ya (Λ c.1) (Θ c.1) g (rp Λ Θ p₀ pref c) = rp Λ Θ p₀ pref c := hg
    refine ⟨(g.1, ⟨g.2.1.1, mem_chG.2 ⟨g.2.1.2, (bar_ya_eq_iff _ _ _ _).1 (congrArg bar hg)⟩⟩), rfl, ?_⟩
    exact congrArg (fun q : PtY ST SG Q y => q.1.1.deco) hg
  · rintro ⟨g, rfl, hg⟩
    exact ⟨⟨_, ya_eq hinj (Λ c.1) (Θ c.1) _ _ rfl g hg⟩, rfl⟩
end GlobalTheory.Mem.Col2.MemChart
