-- Prove2me | solution 1 for GlobalTheory.WachRoots.matrices_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:30.530725+00:00
-- url     : https://prove2.me/submissions/e3aa59c1-07c5-4535-bce3-046e1599b327

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_c7.hex_4a.Thm_GlobalTheory_NL_LevPt_lev_values
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_SenLines_SplitFil_spanIsLines_of_graded
import Theorems.hex_1b.hex_1e.Thm_GlobalTheory_WachRoots_matrices_of_lines
import Theorems.hex_fc.hex_dc.Thm_GlobalTheory_WachRoots_phiNlev_eq
import Theorems.hex_21.hex_41.Thm_GlobalTheory_WachRoots_shiftSer_eq_graded
import Theorems.hex_08.hex_2b.Thm_P2M_GlobalTheory_WachRoots__D_smulA_8f30e8855f32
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
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f) (T : LocLat G Qp LL O) (i : ZMod f) (ζ : LL)
theorem solution [CharZero LL] {n : ℕ} (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (U : Fin n → ℤ)
    (hU : ∀ a, 0 ≤ U a) (d : Fin n → T.V ⊗[Qp] BdR) (hd : LinearIndependent LL d)
    (hζ : IsPrimitiveRoot ζ (PD.p ^ W.s)) (hS : SpanIsLines (W.levN T i ζ) U d LL)
    (hS' : phiNlev W T i ζ = shiftSer 0 (Submodule.span LL (Set.range d))) (γ : W.Gam) (P Γ : Mx (LetA O f) n n)
    (hP : ∀ k, W.φD T (b k : W.DD T) = ∑ m, P m k • (b m : W.DD T))
    (hΓ : ∀ k, W.γD T γ (b k : W.DD T) = ∑ m, Γ m k • (b m : W.DD T)) (χ : LL) (hχ : χ ≠ 0)
    (hγ : ∀ (x : ↥(W.N T)) (j : ℤ), W.levN T i ζ ⟨_, W.N_Γ T γ x x.2⟩ j = χ ^ j • W.levN T i ζ x j) :
    ∃ G H : (Mx LL⟦X⟧ n n)ˣ,
      P.map (W.lev i ζ) =
        (G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat) * (H : Mx LL⟦X⟧ n n) ∧
      Γ.map (W.lev i ζ) *
          ((G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat)).map (rescale χ) =
        (G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat) := by
  have h1 : ∀ y : ↥(W.N T), W.φD T y = ∑ k, W.φA (b.repr y k) • W.φD T (b k : W.DD T) := fun y => by
    conv_lhs => rw [← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, φD_smulA]
  have h2 : ∀ y : ↥(W.N T), W.φD T y ∈ W.N T := fun y => by
    rw [h1]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rw [hP]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (b m).2
  obtain ⟨w, hw, hQ⟩ := ((GlobalTheory.NL.LevPt.lev_values W i ζ ⟨_, hζ⟩).2.2.1 hζ).1
  rw [phiNlev_eq W T i ζ (fun y => ⟨_, h2 y⟩) (fun _ => rfl) hw hQ, shiftSer_eq_graded] at hS'
  refine matrices_of_lines (W.lev i ζ).toRingHom (W.levN T i ζ) b U hU d hd
    (fun a x => funext (W.levN_smul T i ζ a x)) hS (fun y => ⟨_, h2 y⟩)
    (fun y => ⟨fun k => W.φA (b.repr y k), Subtype.ext ?_⟩)
    (SplitFil.spanIsLines_of_graded _ _ d _ (fun y => W.levN_supp T i ζ _) (fun _ => rfl) hS') P Γ
    (fun k => Subtype.ext ?_) χ hχ fun k j => ?_
  · simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1 y
  · simpa only [Submodule.coe_sum, Submodule.coe_smul] using hP k
  · rw [← hγ]
    refine congrArg (fun z => W.levN T i ζ z j) (Subtype.ext ?_)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using (hΓ k).symm
