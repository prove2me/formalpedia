-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_V_ptIdeal_eq_coneIdeal_64b17d4374eb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:25:25.242837+00:00
-- url     : https://prove2.me/submissions/dc230aea-b5cc-4247-aefe-26611fa35078

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Theorems.hex_af.hex_fe.Thm_P2M_ChowFormHeightComparison__CF_V_evaluation_algX_122673a25d02
import Theorems.hex_4d.hex_90.Thm_P2M_ChowFormHeightComparison__CF_V_evaluation_resG_5e9b4981b6f6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {Z : Scheme.{0}} {B : LB Z} {m : ℕ}
variable {κ : Type} [Field κ] {p : Z ⟶ Sp κ} {s : Fin m → B.Sec}
theorem solution (hB : B.IsLB) {k : Fin m} (t : Fin m → Γ(Z, nonzeroLocus (s k)))
    (ht : ∀ j i, resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s j).f i) =
      resG Z (inf_le_left : nonzeroLocus (s k) ⊓ B.U i ≤ nonzeroLocus (s k)) (t j) *
        resG Z (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) ((s k).f i))
    (z : Z) (hz : z ∈ nonzeroLocus (s k)) :
    letI := ((Z.evaluation ⊤ z trivial).hom.comp (algX p ⊤)).toAlgebra
    ptIdeal p s z = GlobalTheory.CompHt.coneIdeal κ (fun j => Z.evaluation _ z hz (t j)) ∧ Z.evaluation _ z hz (t k) = 1 := by
  letI alg : Algebra κ (Z.residueField z) := ((Z.evaluation ⊤ z trivial).hom.comp (algX p ⊤)).toAlgebra
  set y : Fin m → Z.residueField z := fun j => Z.evaluation _ z hz (t j) with hy
  have key : ∀ i (hi : z ∈ B.U i) j, Z.evaluation (B.U i) z hi ((s j).f i) =
      y j * Z.evaluation (B.U i) z hi ((s k).f i) := by
    intro i hi j
    have := congrArg (fun x => Z.evaluation (nonzeroLocus (s k) ⊓ B.U i) z ⟨hz, hi⟩ x) (ht j i)
    dsimp only at this
    rw [map_mul] at this
    have e1 := evaluation_resG (Z := Z) (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) z ⟨hz, hi⟩ ((s j).f i)
    have e2 := evaluation_resG (Z := Z) (inf_le_left : nonzeroLocus (s k) ⊓ B.U i ≤ nonzeroLocus (s k)) z
      ⟨hz, hi⟩ (t j)
    have e3 := evaluation_resG (Z := Z) (inf_le_right : nonzeroLocus (s k) ⊓ B.U i ≤ B.U i) z ⟨hz, hi⟩ ((s k).f i)
    simp only [hy]
    rw [← e1, ← e2, ← e3]
    exact this
  have hcone : ∀ i (hi : z ∈ B.U i), coneHom p s z i hi =
      (Polynomial.aeval (Polynomial.C (Z.evaluation (B.U i) z hi ((s k).f i)) * Polynomial.X)).toRingHom.comp
        (GlobalTheory.CompHt.coneMap κ y).toRingHom := by
    intro i hi
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [coneHom, GlobalTheory.CompHt.coneMap, evaluation_algX, Polynomial.algebraMap_apply,
        RingHom.algebraMap_toAlgebra]
    · intro j
      simp [coneHom, GlobalTheory.CompHt.coneMap, key i hi j]
      ring
  have hz' := hz
  simp only [nonzeroLocus, Opens.mem_iSup] at hz'
  obtain ⟨i₀, hb⟩ := hz'
  have hi₀ : z ∈ B.U i₀ := Z.basicOpen_le _ hb
  have ha : Z.evaluation (B.U i₀) z hi₀ ((s k).f i₀) ≠ 0 :=
    by
    rw [Ne, Scheme.evaluation_eq_zero_iff_notMem_basicOpen, not_not]
    exact hb
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro g hg
    have hg' := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hg i₀) hi₀
    rw [RingHom.mem_ker, hcone i₀ hi₀] at hg'
    show g ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hg'
    rw [← Polynomial.comp_eq_aeval, Polynomial.comp_eq_zero_iff] at hg'
    rcases hg' with h | ⟨_, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => Polynomial.coeff q 1) h
      simp at this
      exact this hb
  · intro g hg
    have hg0 : GlobalTheory.CompHt.coneMap κ y g = 0 := hg
    simp only [ptIdeal, Ideal.mem_iInf, RingHom.mem_ker]
    intro i hi
    rw [hcone i hi]
    simp [hg0]
  · have := key i₀ hi₀ k
    have h1 : (1 : Z.residueField z) * Z.evaluation (B.U i₀) z hi₀ ((s k).f i₀) =
        y k * Z.evaluation (B.U i₀) z hi₀ ((s k).f i₀) := by
      rw [one_mul]
      exact this
    exact (mul_right_cancel₀ ha h1).symm
