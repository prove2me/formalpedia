-- Prove2me | solution 1 for SheetDecomposition.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:49.397939+00:00
-- url     : https://prove2.me/submissions/ef161306-da97-4866-b1fd-106ac91984c6

import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Definitions.hex_30.hex_6d.Def_Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_0d.hex_e3.Thm_GlobalTheory_T_exists_fundamental_set
import Theorems.hex_2f.hex_71.Thm_GlobalTheory_T_exists_group_dictionary
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l} {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {Or : CptOrigin Y S₀ Dc Hd}
  {B : BaseUnif Y Or.sm Dc.j Dc.j' Dc.n} {FF : Fin B.np → Set (Fin Dc.n → ℂ)} {d : Fin B.np → ℕ} (Z : Sheets Or B FF d)
variable (Or)
namespace SheetDecomposition
theorem _root_.solution (h : BaseUnifEx) (hG : Top.Given) : ∃ (B : BaseUnif Y Or.sm Dc.j Dc.j' Dc.n) (FF : Fin B.np → Set (Fin Dc.n → ℂ)),
    ∀ k, (B.F k).IsFundSet (B.Γ k) (FF k) := by
  have hN := Or.N_eq
  obtain ⟨B⟩ := h hG E H D l (Xo l) c Y Or.sm Dc.j Dc.j' Dc.n (by have := Dc.two_le_N; omega)
    (Or.side.imp (fun h => ⟨h.2.1, h.2.2, by have := h.2.2; unfold ComponentData.j'; omega⟩)
      fun h => ⟨h.2.1, h.2.2, by have := h.2.2; unfold ComponentData.j'; omega⟩) rfl
  exact ⟨B, Classical.skolem.1 fun k => GlobalTheory.T.exists_fundamental_set E _ _ _ _ _ _ (B.F k) (GlobalTheory.T.exists_group_dictionary E _ _ _ _ _ _ H (B.F k)).some _ (B.arith k)⟩
end SheetDecomposition
