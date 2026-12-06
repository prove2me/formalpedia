-- Prove2me | solution 1 for GlobalTheory.T.chart_tied_top_level_chain
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:53.356771+00:00
-- url     : https://prove2.me/submissions/95908a0f-b8cb-466f-a164-6e0eceab6ac6

import Mathlib
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_9c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChainStatement
import Theorems.hex_d8.hex_34.Thm_Formalism_L2_Col_spread_shiftW
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_Mem_Base_wts_isOk
import Theorems.hex_54.hex_07.Thm_GlobalTheory_Mem_Col2_OneLevel_cosetIn_of_zero_mem
import Theorems.hex_ea.hex_b3.Thm_GlobalTheory_Mem_Col2_OneLevel_exists_gLevH
import Theorems.hex_ea.hex_3e.Thm_GlobalTheory_Mem_Col2_OneLevel_exists_orbits
import Theorems.hex_87.hex_b2.Thm_GlobalTheory_Mem_Col2_OneLevel_mem_of_read
import Theorems.hex_c1.hex_ff.Thm_GlobalTheory_Mem_Col2_OneLevel_read_of_mem
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
section Lev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
end Lev
end Formalism.L2.Col
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
attribute [local instance] GStep.finβ GStep.decβ GStep.grpG GStep.actD
namespace GStep
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
end GStep
end GlobalTheory.Mem.Col2
end
end
section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
namespace Base
variable (B : Base)
end Base
end
end GlobalTheory.Mem
end
section
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
namespace Base
variable (B : Base)
end Base
end
end GlobalTheory.Mem
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
open Formalism.BasicNotions Formalism.L2.Col GlobalTheory.Mem
namespace GlobalTheory.Mem.Col2
end GlobalTheory.Mem.Col2
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
end Chain
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
namespace GlobalTheory.Mem.Col2.OneLevel
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 8000000
theorem stepBefore_oneLevel : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (G : GLoc (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (I.rec7 l Z).host.g) (Ch : Type) (chOf : (I.stp u I.mu0 (B.R.m - 1)).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) (badG (I.rec7 l Z)) (B.R.m - 1) (Nat.sub_le _ _) (fun c : {c // chOf c = β} => (I.chain l u I.mu0).stab (B.R.m - 1) c.1) (fun c => latCrd (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _) (I.latAt u I.mu0 (B.R.m - 1) c.1))), I.IdG l Z G → I.ReadsK l Z u I.mu0 (B.R.m - 1) (Nat.sub_le _ _) chOf K → ∃ (J : StepLevel (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (gramN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) (B.T u) B.R.f (badG (I.rec7 l Z))) (lamJ : ∀ (j : Fin 2) (v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)), ((I.rec7 l Z).host.g j : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal → HSym (I.rec7 l Z) (B.R.N (B.R.m - 1)) false v →* ℂˣ) (V : GLevH J G (fun _ v _ => HSym (I.rec7 l Z) (B.R.N (B.R.m - 1)) false v) lamJ) (Yb : Type) (_ : Finite Yb) (_ : MulAction J.U Yb) (yb : Ch → Yb), (∀ j v h, V.fr j v h = 1) ∧ (∀ j v h M, ((lamJ j v h M : ℂˣ) : ℂ) = lamSym (G.psi0 j v h) (G.chiB j v h) B.R.k (rSD B.R) B.R.t (B.R.m - 1) M.1.1) ∧ (∀ y : Yb, ∃! β, ∃ κ : J.U, κ • yb β = y) ∧ ∀ β, (K β).lev.Lb = J.Lb ∧ (K β).lev.U ≤ J.U ∧ (∀ κ : J.U, κ.1 ∈ (K β).lev.U ↔ κ • yb β = yb β) ∧ ∀ (κ : (K β).lev.U) (κ' : J.U), κ.1 = κ'.1 → (K β).lev.chi κ = J.chi κ' := by
  intro B X I hOk hPins l Z u G Ch chOf K hG hR
  classical
  obtain ⟨k, H⟩ := hR
  have hm2 := B.R.two_le_m
  have hmj : B.R.m - 1 + 1 = B.R.m := by omega
  have hL := hOk.idx_ok I.mu0
  obtain ⟨b0x, hb0⟩ := hL.last_uniq
  have hsub : ∀ x x' : (I.idx I.mu0).β (B.R.m - 1), x = x' := by
    rw [show B.R.m - 1 = B.R.m - 2 + 1 by omega]
    intro x x'
    rw [hb0 x, hb0 x']
  have hsubI : ∀ b b' : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) (B.R.m - 1), b = b' := by
    rintro ⟨b, hb⟩ ⟨b', hb'⟩
    have h1 : b.isSome := hb.2 (by omega)
    have h2 : b'.isSome := hb'.2 (by omega)
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨x', rfl⟩ := Option.isSome_iff_exists.1 h2
    rw [hsub x x']
  haveI : NeZero (B.R.N (B.R.m - 1)) := ⟨by unfold Ranks.N; have := B.R.m_add_three_le_k; omega⟩
  let b0 : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) (B.R.m - 1) := ⟨some (cast (by rw [show B.R.m - 1 = B.R.m - 2 + 1 by omega]) b0x), by simp; omega⟩
  let q0 : (I.stp u I.mu0 (B.R.m - 1)).D b0 := ⟨(DecoF.base _ _ _ _ _, {z | z - 0 ∈ locLat (rowSG (B.primes X) I.sel (I.tup I.mu0)) (DecoF.base B.fields.E (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))).deco.1.N
      (fun P => if P.1 ∈ (B.primes X).vGs then 0 else ((I.cst I.mu0).M : ℤ))}), by
    show _ ∈ (ysAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) (B.R.m - 1)).ys _
    rw [ysAt_ys_of_eq _ _ _ hmj]
    exact ⟨0, zero_mem _, rfl⟩⟩
  let c0 := (I.stp u I.mu0 (B.R.m - 1)).cl b0 q0
  have zero_act : ∀ (b) (g : (I.stp u I.mu0 (B.R.m - 1)).G b) (p : (I.stp u I.mu0 (B.R.m - 1)).D b), (0 : Sp B.fields.E (B.R.N (B.R.m - 1))) ∈ p.1.2 →
      (0 : Sp B.fields.E (B.R.N (B.R.m - 1))) ∈ ((I.stp u I.mu0 (B.R.m - 1)).act b g p).1.2 := fun b g p h => ⟨0, h, map_zero _⟩
  have h0 : (0 : Sp B.fields.E (B.R.N (B.R.m - 1))) ∈ ((I.stp u I.mu0 (B.R.m - 1)).rep c0).1.2 := by
    obtain ⟨g, hg⟩ := (I.stp u I.mu0 (B.R.m - 1)).exists_mv b0 q0
    letI := (I.stp u I.mu0 (B.R.m - 1)).actD b0
    have e : (I.stp u I.mu0 (B.R.m - 1)).act b0 g⁻¹ q0 = (I.stp u I.mu0 (B.R.m - 1)).rep c0 := by rw [← hg]; exact inv_smul_smul g _
    exact e ▸ zero_act _ _ _ (show (0 : Sp B.fields.E (B.R.N (B.R.m - 1))) - 0 ∈ locLat (rowSG (B.primes X) I.sel (I.tup I.mu0)) (DecoF.base B.fields.E (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K))).deco.1.N
      (fun P => if P.1 ∈ (B.primes X).vGs then 0 else ((I.cst I.mu0).M : ℤ)) by rw [sub_zero]; exact zero_mem _)
  have hcrd := GlobalTheory.Mem.Col2.TC.spaces_in_coordinates I hOk hPins l Z
  have hUA : ∀ β, ∀ x ∈ (K β).lev.U, x ∈ UAd B.sp.cm (B.R.N (B.R.m - 1)) := fun β x hx => by
    have := (((K β).lev.U_eq x).1 hx).1
    rw [(hcrd.2.2.2 (B.R.m - 1) (Nat.sub_le _ _)).1] at this
    exact this
  have hcos : ∀ (p q : PtAt B.R I.sel (I.tup I.mu0) (I.cst I.mu0) u (B.R.m - 1)), (0 : Sp B.fields.E (B.R.N (B.R.m - 1))) ∈ p.1.2 →
      (0 : Sp B.fields.E (B.R.N (B.R.m - 1))) ∈ q.1.2 → cosetIn p = cosetIn q := fun p q hp hq => by
    rw [cosetIn_of_zero_mem hmj p hp, cosetIn_of_zero_mem hmj q hq]
  let β0 := chOf c0
  let J := (K β0).lev
  have hle : ∀ c, ∀ x ∈ (K (chOf c)).lev.U, x ∈ J.U := fun c x hx => by
    obtain ⟨hJ, hm, -⟩ := read_of_mem H c ⟨x, hx⟩ (hUA _ _ hx)
    have e : c.1 = c0.1 := hsubI _ _
    rw [e] at hm
    exact mem_of_read H c0 x hJ hm (hcos _ _ (zero_act _ _ _ h0) h0)
  have hJ0 : ∀ x ∈ J.U, x ∈ J0 B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) := fun x hx =>
    (read_of_mem H c0 ⟨x, hx⟩ (hUA _ _ hx)).1
  have key : ∀ (b b' : Idx I.sel (I.tup I.mu0) (I.idx I.mu0) (B.R.m - 1)) (_ : b = b')
      (z z' : GLG B.fields.E (B.R.N (B.R.m - 1)) (B.primes X).vGs)
      (hz : z ∈ (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) b).grp)
      (hz' : z' ∈ (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) b').grp), z = z' →
      (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) b).chr ⟨z, hz⟩ =
        (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) b').chr ⟨z', hz'⟩ := by
    rintro b _ rfl z _ hz hz' rfl; rfl
  have hchi : ∀ β (κ : (K β).lev.U) (κ' : J.U), κ.1 = κ'.1 → (K β).lev.chi κ = J.chi κ' := by
    intro β κ κ' e
    obtain ⟨c, rfl⟩ := H.onto β
    obtain ⟨hJ, hm, hχ⟩ := read_of_mem H c κ (hUA _ _ κ.2)
    obtain ⟨hJ', hm', hχ'⟩ := read_of_mem H c0 κ' (hUA _ _ κ'.2)
    apply Units.ext
    refine hχ.trans (Eq.trans ?_ hχ'.symm)
    exact congrArg (fun z : B.LLˣ => B.embLL (z : B.LL)) (key _ _ (hsubI _ _) _ _ hm hm' (by
      congr 2; exact Subtype.ext e))
  have hV : ∃ (lamJ : ∀ (a : Fin 2) (v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)), ((I.rec7 l Z).host.g a : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal →
      HSym (I.rec7 l Z) (B.R.N (B.R.m - 1)) false v →* ℂˣ) (V : GLevH J G (fun _ v _ => HSym (I.rec7 l Z) (B.R.N (B.R.m - 1)) false v) lamJ),
      (∀ a v h, V.fr a v h = 1) ∧
      ∀ a v h M, ((lamJ a v h M : ℂˣ) : ℂ) = lamSym (G.psi0 a v h) (G.chiB a v h) B.R.k (rSD B.R) B.R.t (B.R.m - 1) M.1.1 :=
    exists_gLevH (base_fields_primes_ok B X).1 (base_fields_primes_ok B X).2.1 hOk.sel_ok hL (hOk.sharp I.mu0) B.sp.cm hmj
      (cast (by rw [show B.R.m - 1 = B.R.m - 2 + 1 by omega]) b0x) u B.embLL J G (hcrd.2.2.2 (B.R.m - 1) (Nat.sub_le _ _)).1
      hG.piG hG.psi hG.chi (H.lb β0)
      (Subgroup.ext fun x => (show x ∈ J.U ↔ _ from ⟨fun hx => by
          obtain ⟨hJ, hm, -⟩ := read_of_mem H c0 ⟨x, hx⟩ (hUA _ _ hx)
          exact ⟨hJ, (Subgroup.inv_mem_iff _).1 hm⟩,
        fun ⟨hJ, hm⟩ => mem_of_read H c0 x hJ (inv_mem hm) (hcos _ _ (zero_act _ _ _ h0) h0)⟩).trans (mem_levU _ _ _ _ _).symm)
      (fun x => read_of_mem H c0 x (hUA _ _ x.2))
  obtain ⟨lamJ, V, hV1, hV2⟩ := hV
  haveI : Finite Ch := by
    have hfin := ((l.ch u I.mu0).step (B.R.m - 1)).fin_orb
    haveI : Finite (I.stp u I.mu0 (B.R.m - 1)).Cl := @Finite.instSigma _ _ inferInstance hfin
    exact Finite.of_surjective chOf H.onto
  haveI : ∀ w : (B.primes X).vGs, Finite (𝓞 B.fields.E ⧸ w.1.asIdeal) := fun w => Ideal.finiteQuotientOfFreeOfNeBot _ w.1.ne_bot
  let f : J.U →* GLG B.fields.E (B.R.N (B.R.m - 1)) (B.primes X).vGs :=
    { toFun := fun x => redG B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs ⟨x.1, hJ0 x.1 x.2⟩
      map_one' := by rw [← map_one (redG B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs)]; rfl
      map_mul' := fun x y => by rw [← map_mul]; rfl }
  have hker : ∀ β, f.ker ≤ (K β).lev.U.subgroupOf J.U := fun β x hx => by
    obtain ⟨c, rfl⟩ := H.onto β
    have hx1 : f x = 1 := hx
    have hm : (redG B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs ⟨x.1, hJ0 x.1 x.2⟩)⁻¹ ∈
        (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) c.1).grp := by
      rw [show redG B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs ⟨x.1, hJ0 x.1 x.2⟩ = 1 from hx1, inv_one]
      exact one_mem _
    refine mem_of_read H c x.1 (hJ0 x.1 x.2) hm ?_
    letI := (I.stp u I.mu0 (B.R.m - 1)).actD c.1
    have e : ((1 : UF B.fields.E (B.R.N (B.R.m - 1))), (⟨_, hm⟩ : (levGAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) c.1).grp),
        (1 : (levQAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) (B.R.m - 1) c.1).grp)) = (1 : (I.stp u I.mu0 (B.R.m - 1)).G c.1) :=
      Prod.ext rfl (Prod.ext (Subtype.ext (show (redG B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs ⟨x.1, hJ0 x.1 x.2⟩)⁻¹ = 1 by
        rw [show redG B.sp.cm (B.R.N (B.R.m - 1)) ((B.primes X).vT u) (B.primes X).vGs ⟨x.1, hJ0 x.1 x.2⟩ = 1 from hx1, inv_one])) rfl)
    show cosetIn ((_ : (I.stp u I.mu0 (B.R.m - 1)).G c.1) • (I.stp u I.mu0 (B.R.m - 1)).rep c) = _
    rw [e, one_smul]
  have hfi : ∀ β, ((K β).lev.U.subgroupOf J.U).FiniteIndex := fun β => by
    haveI : f.ker.FiniteIndex := inferInstance
    exact Subgroup.finiteIndex_of_le (hker β)
  obtain ⟨Yb, hYb, act, yb, horb, hstab⟩ := exists_orbits (fun β => (K β).lev.U.subgroupOf J.U) hfi
  refine ⟨J, lamJ, V, Yb, hYb, act, yb, hV1, hV2, horb, fun β => ⟨?_, fun x hx => ?_, fun κ => ?_, hchi β⟩⟩
  · ext x
    obtain ⟨c, rfl⟩ := H.onto β
    exact (H.lb _ x).trans (H.lb β0 x).symm
  · obtain ⟨c, rfl⟩ := H.onto β
    exact hle c x hx
  · exact hstab β κ
end GlobalTheory.Mem.Col2.OneLevel
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (G : GLoc (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (I.rec7 l Z).host.g) (Ch : Type) (chOf : (I.stp u I.mu0 (B.R.m - 1)).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) (badG (I.rec7 l Z)) (B.R.m - 1) (Nat.sub_le _ _) (fun c : {c // chOf c = β} => (I.chain l u I.mu0).stab (B.R.m - 1) c.1) (fun c => latCrd (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _) (I.latAt u I.mu0 (B.R.m - 1) c.1))), I.IdG l Z G → I.ReadsK l Z u I.mu0 (B.R.m - 1) (Nat.sub_le _ _) chOf K → ∃ (J : StepLevel (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (gramN (I.rec7 l Z) (B.R.m - 1) (Nat.sub_le _ _)) (B.T u) B.R.f (badG (I.rec7 l Z))) (lamJ : ∀ (j : Fin 2) (v : HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)), ((I.rec7 l Z).host.g j : 𝓞 (I.rec7 l Z).host.F) ∈ v.asIdeal → HSym (I.rec7 l Z) (B.R.N (B.R.m - 1)) false v →* ℂˣ) (V : GLevH J G (fun _ v _ => HSym (I.rec7 l Z) (B.R.N (B.R.m - 1)) false v) lamJ) (Yb : Type) (_ : Finite Yb) (_ : MulAction J.U Yb) (yb : Ch → Yb), (∀ j v h, V.fr j v h = 1) ∧ (∀ j v h M, ((lamJ j v h M : ℂˣ) : ℂ) = lamSym (G.psi0 j v h) (G.chiB j v h) B.R.k (rSD B.R) B.R.t (B.R.m - 1) M.1.1) ∧ (∀ y : Yb, ∃! β, ∃ κ : J.U, κ • yb β = y) ∧ ∀ β, (K β).lev.Lb = J.Lb ∧ (K β).lev.U ≤ J.U ∧ (∀ κ : J.U, κ.1 ∈ (K β).lev.U ↔ κ • yb β = yb β) ∧ ∀ (κ : (K β).lev.U) (κ' : J.U), κ.1 = κ'.1 → (K β).lev.chi κ = J.chi κ' := by
  first | exact @GlobalTheory.Mem.Col2.OneLevel.stepBefore_oneLevel | exact GlobalTheory.Mem.Col2.OneLevel.stepBefore_oneLevel | (intros; apply GlobalTheory.Mem.Col2.OneLevel.stepBefore_oneLevel <;> assumption)
