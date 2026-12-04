-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat.exists_dictDat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:29.285174+00:00
-- url     : https://prove2.me/submissions/87a05a20-60f0-4460-a647-f83f93bc0236

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat
variable {T : CoreJ D} {i : Fin D.R.m} (Y : RowDat T G i)
variable (R : RealDat D A Ks)
omit [Group G] [Fintype G]
namespace GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat
theorem _root_.solution (h : LawsJ T) :
    ∃ d : DictDat Y.U, d.Is (Wc D i) (rank_Wc i) Y.dict Y.ι (T.x₀ ((i : ℕ) + 1) Y.σ) := by
  obtain ⟨hr, g, e, F, ik, φ, th, -, -, h3, h4⟩ :=
    h.adPin ((i : ℕ) + 1) ⟨Nat.le_add_left _ _, i.2⟩ Y.σ T.toCore.good_σ₀
  have key : ∀ (W : HSp D) (hV : T.V ((i : ℕ) + 1) Y.σ = W) (hW : W.rank = D.R.r),
      DictLat Y.U W hW (castDict hV (T.dict ((i : ℕ) + 1) Y.σ))
        (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hW) ∘ₗ T.iota ((i : ℕ) + 1)) e F ik φ th
        (T.x₀ ((i : ℕ) + 1) Y.σ) := by
    intro W hV hW
    subst hV
    exact h4
  exact ⟨⟨g, e, F, ik, φ, th⟩, h3, key _ Y.hV _⟩
end GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.RowDat
