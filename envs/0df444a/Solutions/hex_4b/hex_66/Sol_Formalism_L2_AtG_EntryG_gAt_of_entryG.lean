-- Prove2me | solution 1 for Formalism.L2.AtG.EntryG.gAt_of_entryG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:41:09.157328+00:00
-- url     : https://prove2.me/submissions/6b171d05-77e8-4e19-84b3-80c0d99dc262

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
import Theorems.hex_2e.hex_55.Thm_Formalism_L2_AtG_EntryG_entry_bound
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AtG Formalism.L2.AtG.EntryG
open Formalism.L2.Col (Fields Sp HomE homAt divLat IsSdLat)
open Formalism.L2.Ker (Amb DVar)
open Formalism.L2.AlgTh (KerStd SplitS JetAtSplit IsQInt GAt)
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
variable {X : Fields}
namespace Formalism.L2.AtG.EntryG
theorem _root_.solution (hJ : JetAtSplit) (A : Amb X) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < A.d) (lam : ℂ) (hlam : lam ≠ 0)
    (ϖ : ℂ) (pE : 𝓞 X.E) {Bs : DefBase X.K} {Df : DefSide Bs} (Dc : DefCols Df) (u : Dc.Mem) (t : Bs.Tup)
    (Nu : Submodule (𝓞 X.K) (Fin (Dc.a u) → X.K)) (w : HeightOneSpectrum (𝓞 X.K)) (g : ℕ) [Fact g.Prime]
    (Dg : Bs.J → ℕ) (ab : Bs.J → ℕ × ℕ) (e : Bs.J → ℝ)
    (hg2 : g ≠ 2) (hgd : ¬ g ∣ A.d) (hϖ : IsQInt A.d ϖ) (hϖϖ : ϖ * conj ϖ = (g : ℂ)) (pb : X.K) (hpb : A.σ₀ pb = conj ϖ)
    (h : EntryG A a₀ b₀ c₀ ha hd lam hlam ϖ pE Dc u t Nu w g Dg ab e) :
    GAt Dc u t Nu w g pb Dg (fun j => ((Fintype.card X.Tau * (ab j).2 * (ab j).1 : ℕ) : ℝ) - e j) := by
  obtain ⟨ι, Y, D, j1, hι, hY, hc, hr, hl, hu, hD, hgD, he⟩ := h
  refine ⟨(ι : ℂ →+* ℂ_[g]).comp A.σ₀, Y, D, j1, hι, hY, hc, hr, hl, hu, hD, hgD, fun π j => ?_⟩
  have hb := entry_bound hJ A a₀ b₀ c₀ ha hd lam hlam ι ϖ pE hg2 hgd hϖ hϖϖ (he π j)
  have hpi : ((ι : ℂ →+* ℂ_[g]).comp A.σ₀) pb = ι (conj ϖ) := by
    rw [RingHom.comp_apply, hpb]
    rfl
  rw [hpi]
  exact hb
end Formalism.L2.AtG.EntryG
