-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.frEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:43.270021+00:00
-- url     : https://prove2.me/submissions/a3718848-7201-4ab4-93f7-db93cd125aa2

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open PAlg
variable {l : ℕ} [Fact l.Prime]
private theorem rd_ext (A : PAlg l) (m : ℕ) (ψ : A.U →+* Qb A)
    (h : ∀ x : A.W, ψ (A.th x) = Ideal.Quotient.mk _ (x.coeff 0) ^ l ^ m) : ψ = rd A m :=
  RingHom.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (h y).trans (rd_th A m y).symm
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
private theorem pull_sq {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
    {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} {σ : R →+* R} (a : CH.Mor F F σ) (a' : CH.Mor F' F' σ)
    (b : CH.Mor F F' (RingHom.id R)) (j : ℕ)
    (h : ∀ c : CH.Cn F j, a'.pullC j (b.pullC j c) = b.pullC j (a.pullC j c)) (x : CH.H F j) :
    a'.pull j (b.pull j x) = b.pull j (a.pull j x) := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (Submodule.Quotient.mk (p := ((CH.cx F').B j).submoduleOf ((CH.cx F').Z j))) (Subtype.ext (h c.1))
private theorem phi_pull {P P' : PAlg l ⥤ Type} (u : P ⟶ P') (n j : ℕ) (x : MH P' n j) :
    phiH P n j (pullH u n j x) = pullH u n j (phiH P' n j x) :=
  pull_sq (phiMor P' n) (phiMor P n) (pullMor u n) j (fun c => funext fun s => rfl) x
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
open UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.FrEx := by
  intro l _ O _ X q κ g m f hg
  refine ⟨⟨frT f hg, fun A φ hφ y => ?_⟩, fun h => ⟨rdT m h, fun A ψ hψ y => ?_⟩, fun P P' u n j x => phi_pull u n j x⟩
  · have e : φ = pw A f := RingHom.ext fun x => (hφ x).trans (pw_apply A f x).symm
    rw [e]; rfl
  · rw [rd_ext A m ψ hψ]; rfl
end UpperTheory.Ru.crystallineComparison
