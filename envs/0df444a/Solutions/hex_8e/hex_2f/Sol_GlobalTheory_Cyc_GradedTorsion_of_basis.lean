-- Prove2me | solution 1 for GlobalTheory.Cyc.GradedTorsion.of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:02:01.042177+00:00
-- url     : https://prove2.me/submissions/e51ca28e-450c-4cd2-92fc-29779c6c64a2

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_23.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeTateBasisOfCrystallineOverKsStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateBasisOfIsDecompletionAtLevelStatement
import Definitions.hex_07.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBallStatement
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOCStatement
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Theorems.hex_b8.hex_92.Thm_GlobalTheory_Cyc_GradedTorsion_zC_pow_l
import Theorems.hex_4e.hex_f9.Thm_GlobalTheory_Cyc_GradedTorsion_sandwich
import Theorems.hex_59.hex_ad.Thm_GlobalTheory_Cyc_GradedTorsion_transfer
import Theorems.hex_45.hex_13.Thm_GlobalTheory_Cyc_GradedTorsion_exists_coord
import Theorems.hex_55.hex_38.Thm_GlobalTheory_Cyc_GradedTorsion_coord_equivariant
import Theorems.hex_74.hex_89.Thm_GlobalTheory_Cyc_GradedTorsion_rI_eq
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_d4.hex_45.Thm_GlobalTheory_Sandwich_sandwich
import Theorems.hex_24.hex_fd.Thm_GlobalTheory_T_cocycle_twist_coboundary_on_ball
import Theorems.hex_dc.hex_c5.Thm_GlobalTheory_T_hodgeTateBasis_of_isDecompletionAtLevel
import Theorems.hex_7f.hex_d9.Thm_GlobalTheory_T_xiGradedPiece_iso_twistedOC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter TensorProduct Matrix
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.GradedTorsion
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.GradedTorsion
theorem _root_.solution (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l)
    {T : Type} [AddCommGroup T] [Module ℤ_[l] T] (m : ℕ) (hlev : Lev l m)
    (ρ : ↥(Gj K m) →* (T →ₗ[ℤ_[l]] T)) (i : ℤ)
    (J : Set ℤ) (hfin : J.Finite) {d : ℕ} {M U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)}
    (b : Module.Basis (Fin d) ℤ_[l] T)
    (hb : ∀ (σ : ↥(Gj K m)) a j, M σ a j = zC (b.repr (ρ σ (b j)) a))
    {Dm : Matrix (Fin d) (Fin d) (PadicComplex l)} {g : GQ l}
    (hD : IsDec AI.actC P.χQ K m M Dm U g) (hHT : HTBasis AI.actC P.χQ (Gj K m) M J) :
    @TorsKilledBy ℤ_[l] _ _ _ _ _ _ _ ((Ideal.span {(l : ℤ_[l])}).adicModuleTopology _)
      (repQ AI (Gj K m) ρ i (i + 1)) (l : ℤ_[l]) ((l : ℤ_[l]) ^ (2 + max 1 (rI l m J i))) := by
  have ha : IsActC AI.actC := ⟨AI.actC_ext, AI.actC_norm⟩
  have hχ : IsCyc P.χQ := P.χQ_cyc
  have hHT' := GlobalTheory.T.hodgeTateBasis_of_isDecompletionAtLevel l _ _ ha hχ K _ d M U Dm g _ hD hHT
  have hJ : J = (hfin.toFinset : Set ℤ) := hfin.coe_toFinset.symm
  have hc6 := GlobalTheory.T.cocycle_twist_coboundary_on_ball l _ _ ha hχ K _ d hlev U g hD.2.2.2.1 hfin.toFinset (hJ ▸ hHT') i
  rw [← rI_eq, ← hJ] at hc6
  have hs := sandwich hD i _ hc6
  obtain ⟨Φ, hinj, hr, hz, hact⟩ := GlobalTheory.T.xiGradedPiece_iso_twistedOC l P AI i
  obtain ⟨Ψ, hΨi, hΨr, hΨz, hΨ⟩ := exists_coord b Φ hinj hr hz
  have hn : 2 + max 1 (rI l m J i) = 1 + max 1 (rI l m J i) + 1 := by omega
  rw [hn]
  refine transfer _ (twAct AI.actC P.χQ i M) Ψ hΨi hΨr
    (fun k x => by rw [hΨz, zC_pow_l]) (fun σ x => ?_) _ hs
  have hζ : (σ : GQ l) (P.ζQ 1) = P.ζQ 1 := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).1 σ.2 _ ?_
    refine (le_sup_right : _ ≤ Ks K _) (IntermediateField.subset_adjoin _ _ ?_)
    show P.ζQ 1 ^ (l ^ m) = 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlev.1
    have h1 : P.ζQ 1 ^ l = 1 := (P.ζQ_succ 0).trans P.ζQ_zero
    rw [pow_add, pow_one, pow_mul, h1, one_pow]
  exact coord_equivariant ha _ i b Φ Ψ hΨ M σ (ρ σ)
    (actQab (xiOK AI) i (i + 1) σ) (hb σ) (hact σ hζ) x
end GlobalTheory.Cyc.GradedTorsion
