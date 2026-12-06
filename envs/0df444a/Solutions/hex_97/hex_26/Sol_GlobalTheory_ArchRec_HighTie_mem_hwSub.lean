-- Prove2me | solution 1 for GlobalTheory.ArchRec.HighTie.mem_hwSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:34:30.397316+00:00
-- url     : https://prove2.me/submissions/ebf2205c-a7fd-4578-98e1-22a30cecd198

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelIsometryUnitHighestVectorIff
import Theorems.hex_c4.hex_35.Thm_GlobalTheory_ArchRec_HighTie_Eab_bracket
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_ArchRec_HighTie_orth_act
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_ArchRec_HighTie_wt_iff
import Theorems.hex_03.hex_27.Thm_GlobalTheory_HolDict_BorelK_not_cdom
import Theorems.hex_f8.hex_01.Thm_GlobalTheory_HolDict_BorelK_orth_of_not_cdom
import Theorems.hex_82.hex_7c.Thm_GlobalTheory_HolDict_BorelK_stable_sSup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.HighTie
open GlobalTheory.RealPar.TorusWt GlobalTheory.RealPar.KStabLie GlobalTheory.CoverKGen
variable {p q n : ℕ} {T : GrpData p q}
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {R : DSRep T}
  {br cj : Bool} {e : Ix p q ≃ Fin V.rank} {m : ℤ} {U : M.H τ → R.U.H}
theorem solution {lam : Ix p q → ℚ} {c : ℚ} (hp : IsParam lam) (ho : IsOrd (M.ε τ) (M.lam τ) lam c (sg br cj) e)
    (hm : (m : ℚ) = 2 * c) (h : Comparison₂ R M τ br cj e m U) {x : M.H τ} {v : R.HK.V} (hv : U x = R.ι v)
    (hx : x ∈ lowKSub (M.ε τ) (M.lam τ) (M.σ τ))
    (hw : IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)) x) :
    v ∈ hwSub R.HK.act (blattner lam) := by
  have hσ := (M.ds τ).2.2.1
  have h1 := (wt_iff h hm (ν := fun a => (blattner lam a : ℝ)) (fun a => by rw [ho.2.2 a]; push_cast; rfl) hv).1 hw
  simp only [hwSub, wtSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨fun a => by simpa using h1 a, fun a b hab => ?_⟩
  obtain ⟨y, hy⟩ := h.bij.2 (R.ι (R.HK.act (Eab a b) v))
  have h2 : IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ)
      (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ) + sg br cj • Formalism.REAL.root (e a) (e b)) y := by
    refine (wt_iff h hm (ν := fun x => (blattner lam x : ℝ) +
      ((if x = a then 1 else 0) - (if x = b then 1 else 0))) (fun x => ?_) hy).2 fun x => ?_
    · rw [Pi.add_apply, ho.2.2 x]
      simp only [Formalism.REAL.root, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq,
        smul_eq_mul]
      push_cast
      ring
    · have := congrArg (fun f : Module.End ℂ R.HK.V => f v) (R.HK.lie (Eab x x) (Eab a b))
      simp only [Eab_bracket, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, h1] at this
      rw [Complex.ofReal_add, add_smul, this]
      abel
  have hlt : ((lam b + c : ℚ) : ℝ) < ((lam a + c : ℚ) : ℝ) := by
    have := hp.2.1 a b hab
    exact_mod_cast (by linarith : lam b + c < lam a + c)
  have hanti : StrictAnti (M.lam τ) := (M.enum τ).1
  have h3 : ¬ CDom (M.ε τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ) + sg br cj • Formalism.REAL.root (e a) (e b))
      (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ)) := by
    have ha := ho.2.1 a
    have hb := ho.2.1 b
    by_cases hs : br = cj
    · have s1 : sg br cj = 1 := if_pos hs
      rw [s1] at ha hb ⊢
      rw [one_smul]
      exact GlobalTheory.HolDict.BorelK.not_cdom _ (hanti.lt_iff_gt.1 (by linarith))
    · have s1 : sg br cj = -1 := if_neg hs
      rw [s1] at ha hb ⊢
      rw [show (-1 : ℝ) • Formalism.REAL.root (e a) (e b) = Formalism.REAL.root (e b) (e a) by simp [Formalism.REAL.root]]
      exact GlobalTheory.HolDict.BorelK.not_cdom _ (hanti.lt_iff_gt.1 (by linarith))
  have hK : IsKC (Eab a b) := by
    intro x y hxy
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩
    cases a <;> cases b <;> simp_all [posC, sameBlock]
  have h4 := orth_act h ho.1 GlobalTheory.HolDict.BorelK.stable_sSup hx
    (GlobalTheory.HolDict.BorelK.orth_of_not_cdom hσ h2 h3) hv hK
  rw [hy, inner_self_eq_zero] at h4
  exact R.ι_inj (by rw [h4, map_zero])
