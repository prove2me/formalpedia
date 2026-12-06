-- Prove2me | solution 1 for GlobalTheory.FrameConst.exists_genReads_of_unitAt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:21:48.248545+00:00
-- url     : https://prove2.me/submissions/36285786-71d1-4c59-a3b9-70c7cbe0638a

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_42.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGenReads
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_d5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdentityClassLatticeEqSelfDualFrameLattice
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_b7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenReadsOfUnitAt
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_Dict_exists_dic
import Theorems.hex_de.hex_f1.Thm_GlobalTheory_Dict_exists_ex_transport
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_fb.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_TB_ValAt_famHol
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
end
end GlobalTheory.ThFr
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameConst
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom}
set_option maxHeartbeats 1000000
theorem solution (hσ : GoodEmb c σ) (hU : IsUnf U) (h1 : 1 ≤ r) (Wt : UnfAt U k x) (Y : UnitAt Wt) :
    ∃ (bas : (Fin Wt.g ⊕ Fin Wt.g → ℤ) ≃ₗ[ℤ] (U.X k).Λ) (idx : Fin Wt.g ≃ (U.X k).Ψ × Fin r),
      IsSympl (U.X k) bas ∧ IdxIs c σ (U.X k) idx Wt.e ∧ GenReads U k bas idx Wt.e x Y.θ ∧
        ∀ z w, hermForm Y.Hm z w = hx (U.X k) bas idx x.1 z w := by
  letI : Algebra c.F ℂ := σ.toAlgebra
  have hU' : Formalism.L2.PjFree.IsUnf (Formalism.L2.PjFree.Unf.ofPj U) := hU
  obtain ⟨W0⟩ := nonempty_uw hU'
  obtain ⟨hκ, hsd, -⟩ := GlobalTheory.Dict.uw_lattice E H Dw l Xo c σ _ _ hσ hU' h1 W0 k
  have hκ : (U.X k).κ0 = 2 * (U.X k).ξ0 := hκ
  have hdom : Formalism.L2.Pj.Dom (fun _ : (E →+* ℂ) × ℕ => 0) 0 := ⟨fun _ => antitone_const, by simp⟩
  obtain ⟨Dc, hDe, -⟩ := GlobalTheory.Dict.exists_dic E H Dw l c σ _ Wt.g 0 (U.X k) (fun _ => 0) Wt.e hσ hU.1
    (hU.2.1 k).1 (hU.2.1 k).2 hsd hdom
  have hper : ∀ x v j, pv (U.X k) Dc.idx x v j = perFr (U.X k) x v (relab c σ (Wt.e j).1) (Wt.e j).2 := fun x v j => by
    rw [Dc.per_eq, hDe]
    rfl
  have hty : ∀ j, rowType (U.X k) (Dc.idx j) = relab c σ (Wt.e j).1 := fun j => by
    rw [Dc.ty_eq, hDe]
    rfl
  have hb := Dc.sympl
  generalize Dc.bas = bas at hb
  generalize Dc.idx = idx at hper hty
  obtain ⟨-, -, -, -, -, -, huniq, -⟩ := GlobalTheory.Dict.hx_laws E r (U.X k) Wt.g bas idx 0 hb (by simp) x.1 x.2
  obtain ⟨ex, hl, e1, e2, e3, e4, -⟩ := exists_ex_transport Wt.F (Wt.ik k) Wt.Pm Wt.per
    (unC (Formalism.L2.PjFree.Unf.ofPj U) k x).x Wt.pt
  have hpv : ∀ a, Wt.Pm a = pv (U.X k) idx x.1 (Wt.φ k a : Fin r → E) := fun a => by
    funext j
    rw [Wt.pm_eq, hper]
  have hsurj : ∀ v ∈ (U.X k).Λ, ∃ a, (Wt.φ k a : Fin r → E) = v := fun v hv =>
    ⟨(Wt.φ k).symm ⟨v, hv⟩, by simp⟩
  have hrange : ∀ z, z ∈ Wt.Pm.range ↔ ∃ v ∈ (U.X k).Λ, z = pv (U.X k) idx x.1 v := fun z => by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, (Wt.φ k a).2, hpv a⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj v hv
      exact ⟨a, hpv a⟩
  have hEF : ∀ a b, (((Wt.F.Di (Wt.ik k)).EF a b : ℤ) : ℚ) = EF (U.X k) (Wt.φ k a : Fin r → E) (Wt.φ k b) := by
    intro a b
    rw [Wt.isom, EF_def, hκ]
    congr 1; ring
  have hhx : ∀ z w, hermForm Y.Hm z w = hx (U.X k) bas idx x.1 z w := by
    refine (huniq _ (U.X k).Λ_span).2 Y.Hm Y.herm ?_
    intro u hu v hv
    obtain ⟨a, rfl⟩ := hsurj u hu
    obtain ⟨b, rfl⟩ := hsurj v hv
    rw [← hpv, ← hpv, Y.c1, ← hEF]
    simp
  have hl' : (fun z => (ex z).left) = fun z => (Wt.F.ex (Wt.ik k) Wt.Pm z).left := funext hl
  refine ⟨bas, idx, hb, ⟨hper, hty⟩,
         ⟨{ ex := ex
            ex_add := e1
            ex_onto := e2
            ex_ker := fun z => (e3 z).trans (hrange z)
            ex_lin := fun a z => by simp only [hty]; exact e4 a z
            hol := ?_
            der := fun ℓ => by rw [hl']; exact Wt.der ℓ.1 ℓ.2
            fr := Y.fr
            fr_hol := fun j => by simp only [hl]; exact Y.c2 j
            fr_ne := fun j z => by rw [hl]; exact Y.c3 j z
            fr_g := fun j j' z => by rw [hl]; exact Y.c4 j j' z
            fr_0 := fun j => by rw [hl]; exact Y.c5 j
            χ := fun v => Y.χl (pv (U.X k) idx x.1 v)
            χ_norm := ?_
            fr_per := ?_ }, ?_⟩, hhx⟩
  · rw [hl']
    intro V f
    have := ReciprocityTheory.ChartRestriction.G.TB.ValAt.famHol Wt.F (Wt.ik k) Wt.Pm Wt.per V f
    simpa only [Set.mem_univ, true_and] using this
  · intro v hv
    obtain ⟨a, rfl⟩ := hsurj v hv
    rw [← hpv]
    obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1
      (Xo.univ.t.PP.isLB.cover.ge (Set.mem_univ ((ex 0).left (IsLocalRing.closedPoint ℂ))))
    exact (Y.c6 a j 0).1
  · intro v hv j z
    obtain ⟨a, rfl⟩ := hsurj v hv
    rw [hl, ← hpv, ← hhx, ← hhx]
    exact (Y.c6 a j z).2
  · intro j z pt
    show _ = (ex z).left → _ → ⊤ ≤ (ex z).left ⁻¹ᵁ _ → _ = Y.θ z * Y.fr j z ^ (1 : ℤ)
    rw [hl, zpow_one]
    exact Y.c7 j z pt
