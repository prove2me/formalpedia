-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:31:35.046479+00:00
-- url     : https://prove2.me/submissions/49a8040d-5412-4113-8ac0-5efc7a70eb0c

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_33.hex_c5.Thm_GlobalTheory_WeightOrderLemmas_main_field
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution : ∀ (E : Type) [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (n : ℕ) (Ix : Type) [inst_3 : Fintype Ix] (pl : Ix → E →+* ℂ), GlobalTheory.FrameRead.IsEnum H pl → ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.p Dw + ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.q Dw ≤ n → ∀ (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) (a : (E →+* ℂ) × ℕ → ℕ) (s : Ix → ℤ) (lam : Ix → Formalism.BasicNotions.DomWeight n), (∀ (τ : E →+* ℂ), Antitone fun (i : ℕ) ↦ a (τ, i)) → GlobalTheory.FrameRead.WtIs Dw pl a s lam → (∀ P ∈ Formalism.L2.Pj.HHa (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) NumberField.ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) fun (τ : E →+* ℂ) (i : ℕ) ↦ a (τ, i), ∃ F ∈ Formalism.L2.DIV.VV (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) lam, DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) P = GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * F) ∧ (∀ F ∈ Formalism.L2.DIV.VV (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) lam, ∃! P : MvPolynomial (Formalism.L2.Pj.Letter (E →+* ℂ) (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n) ↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c), (P ∈ Formalism.L2.Pj.HHa (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) NumberField.ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) fun (τ : E →+* ℂ) (i : ℕ) ↦ a (τ, i)) ∧ DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) P = GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * F) ∧ ∀ (g : Ix → GL (Fin n) ↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)), ∀ P ∈ Formalism.L2.Pj.HHa (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum.mult Dw) n (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) NumberField.ComplexEmbedding.conjugate (Formalism.L2.Pj.InPsi H) fun (τ : E →+* ℂ) (i : ℕ) ↦ a (τ, i), ∀ F ∈ Formalism.L2.DIV.VV (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) lam, DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) P = GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * F → DFunLike.coe (GlobalTheory.FrameRead.cof Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) n) (DFunLike.coe (GlobalTheory.FrameRead.letAct Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) g) P) = (∏ t : Ix, Matrix.det (Units.val (g t)) ^ (-s t)) • (GlobalTheory.FrameRead.detFac Dw pl (↥(ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff.F c)) a s lam * DFunLike.coe (Formalism.L2.DIV.actP lam g) F) :=
  fun _ _ _ _ _ Dw _ _ _ _ he h _ c a s lam ha hw =>
    main_field Dw he (c.F.val : c.F →+* ℂ) h a s lam ha hw
end GlobalTheory.WeightOrderLemmas
