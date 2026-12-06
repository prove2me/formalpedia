-- Prove2me | solution 1 for GlobalTheory.T.isometry_matching_lattices_matches_spherical_ops
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:07:40.331195+00:00
-- url     : https://prove2.me/submissions/f8c569c2-d2e8-4748-a33c-6c259402e24c

import Mathlib
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ee.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOpsStatement
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_HeckeTrans_conj_inv
import Theorems.hex_0e.hex_9b.Thm_GlobalTheory_HeckeTrans_finE_unswap
import Theorems.hex_1e.hex_84.Thm_GlobalTheory_HeckeTrans_frame_inv
import Theorems.hex_18.hex_06.Thm_GlobalTheory_HeckeTrans_lat_inv
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_HeckeTrans_map_conj
import Theorems.hex_e4.hex_9e.Thm_GlobalTheory_HeckeTrans_map_mul_one
import Theorems.hex_c6.hex_f2.Thm_GlobalTheory_HeckeTrans_mulVec_map_inv
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_HeckeTrans_supp_conj
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_HeckeTrans_swap_unswap
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_9a.hex_58.Thm_GlobalTheory_LatLoc_loc_transfer
import Theorems.hex_cb.hex_da.Thm_GlobalTheory_LevSplit_hatL_smul
import Theorems.hex_7d.hex_d6.Thm_GlobalTheory_LevSplit_idem_div_int
import Theorems.hex_ea.hex_29.Thm_GlobalTheory_LevSplit_latHat_iff
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_SphTrans_cosetRep_transfer
import Theorems.hex_02.hex_b0.Thm_GlobalTheory_SphTrans_div_conj
import Theorems.hex_62.hex_2e.Thm_GlobalTheory_SphTrans_mul_of_isPrimeIdem
import Theorems.hex_2e.hex_1a.Thm_GlobalTheory_SphTrans_stab_iff_conj
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_SphTrans_suppF_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
namespace GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {D : D7}
set_option maxHeartbeats 800000
theorem lamHat_loc (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ)
    {P : Pl D.host.E} {e f : Formalism.L2.Theta.AE D} (hB : IsBaseFrame V β Λ N) (hN : ((N : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal)
    (hP : IsPrimeIdem P e f) (hff : f * f = f) (y : Fin V.rank → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E) :
    (y ∈ Formalism.L2.NTheta.LamHat V → (fun a => finPart D f * y a) ∈ Formalism.L2.NTheta.LamHat V) ∧
      ((fun a => finPart D f * y a) ∈ Formalism.L2.NTheta.LamHat V ↔
        ∀ i, (β⁻¹).val.mulVec (fun a => swapAE D (finPart D f * y a)) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) := by
  obtain ⟨hfr, -, -, h01, h10⟩ := hB
  have key : ∀ z, z ∈ Formalism.L2.NTheta.LamHat V ↔
      (fun i => swapAE D (z i)) ∈ Formalism.L2.Herm.hatL (F := D.host.F) (GlobalTheory.LevSplit.L0sub V) :=
    fun z => GlobalTheory.LevSplit.latHat_iff (GlobalTheory.LevSplit.L0sub V) z
  obtain ⟨u, hu⟩ := GlobalTheory.LevSplit.idem_div_int hP N N (by simp) hN hN
  have hu' : (u : Lev.EAf D) * (N : Lev.EAf D) = GlobalTheory.LevSplit.finSw D f := by
    rw [← hu, map_natCast]; rfl
  obtain ⟨φ, hφ'⟩ : ∃ φ : Formalism.L2.Herm.intAf D.host.F D.host.E, (φ : Lev.EAf D) = GlobalTheory.LevSplit.finSw D f :=
    ⟨u * oToS D.host.F D.host.E N, hu⟩
  have hε : GlobalTheory.LevSplit.finSw D f * GlobalTheory.LevSplit.finSw D f = GlobalTheory.LevSplit.finSw D f := by
    rw [← map_mul, hff]
  have hsw : (fun a => swapAE D (finPart D f * y a)) = fun a => GlobalTheory.LevSplit.finSw D f * swapAE D (y a) :=
    funext fun a => map_mul _ _ _
  have a01 := GlobalTheory.LevSplit.hatL_smul (F := D.host.F) (GlobalTheory.LevSplit.L0sub V) Λ N h01
  have a10 := GlobalTheory.LevSplit.hatL_smul (F := D.host.F) Λ (GlobalTheory.LevSplit.L0sub V) N h10
  constructor
  · intro hy
    refine (key _).2 ?_
    rw [hsw, ← hφ']
    exact Submodule.smul_mem _ φ ((key y).1 hy)
  · refine (key _).trans (Iff.trans ?_ (hfr _))
    rw [hsw]
    exact ⟨GlobalTheory.LatLoc.loc_transfer _ _ N u _ hu' hε a01 _, GlobalTheory.LatLoc.loc_transfer _ _ N u _ hu' hε a10 _⟩
end GlobalTheory.SphTrans
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
namespace GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {D : D7}
set_option maxHeartbeats 800000
theorem transfer {V V' : HSp D} (hr : V'.rank = V.rank) {P : Pl D.host.E}
    (J : Matrix (Fin V'.rank) (Fin V.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))
    (J' : Matrix (Fin V.rank) (Fin V'.rank) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F ⊗[D.host.F] D.host.E))
    (h1 : HMul.hMul J J' = 1) (h2 : HMul.hMul J' J = 1) (Φ : GfC V ≃* GfC V')
    (hc : ∀ g : GfC V, HMul.hMul (finMat D.sp.cm.sig V'.gram (Φ g : GA D V')) J =
      HMul.hMul J (finMat D.sp.cm.sig V.gram (g : GA D V)))
    (hL : ∀ e f, IsPrimeIdem P e f →
      ∀ y, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V ↔ finPart D f • J.mulVec y ∈ Formalism.L2.NTheta.LamHat V')
    (loc : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V)
    (loc' : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V', finPart D f • y ∈ Formalism.L2.NTheta.LamHat V')
    {R : Finset (GA D V)} {R' : Finset (GA D V')} (hR' : ∀ k ∈ R', k ∈ GfC V')
    (hRR : ∀ k : GfC V, (k : GA D V) ∈ R ↔ (Φ k : GA D V') ∈ R') {d : List ℤ} (h : GlobalTheory.Hk3.SphOp V P d R) :
    GlobalTheory.Hk3.SphOp V' P d R' := by
  obtain ⟨e, f, ϖ, α, hO, hP, p1, p2, hd, -, -, hα, ⟨hlen, hdiv⟩, hR, hC⟩ := h
  obtain ⟨-, -, T3, -⟩ := GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V
  obtain ⟨hff, -, hG, -⟩ := T3 P e f hP
  have hef : finPart D e * finPart D f = finPart D e := by rw [← RingHom.map_mul, mul_of_isPrimeIdem hP hff]
  have hc' := fun g => conj_inv h1 h2 (hc g)
  have hS : ∀ g : GfC V, SuppF V f g ↔ SuppF V' f (Φ g) := fun g => by
    rw [suppF_iff f g.2, suppF_iff f (Φ g).2]
    exact ⟨supp_conj h1 (hc g), supp_conj h2 (hc' g)⟩
  refine ⟨e, f, ϖ, Φ ⟨α, hG α hα⟩, hO, hP, p1, p2, hd, fun _ _ => Iff.rfl, fun _ _ _ => rfl, (hS ⟨α, _⟩).1 hα,
    ⟨hlen.trans hr.symm, ?_⟩, fun γ' hγ' => ?_, ?_⟩
  · exact div_conj hr (intAE D) (fun i => finPart D (incA D ((ϖ : D.host.E) ^ (d.getD i 0)))) hef h1
      (hc ⟨α, hG α hα⟩) (hL e f hP) (loc e f hP) (loc' e f hP) hdiv
  · obtain ⟨g, e₃⟩ := Φ.surjective ⟨γ', hR' _ hγ'⟩
    obtain rfl : γ' = (Φ g : GA D V') := by rw [e₃]
    exact (hS g).1 (hR _ ((hRR g).2 hγ'))
  · refine cosetRep_transfer Φ (fun k hk => hk.1.1) (fun k hk => hk.1.1) (fun k => ?_) hR' hRR ⟨α, hG α hα⟩ hC
    constructor
    · rintro ⟨⟨-, a, -⟩, b⟩
      have b' := (hS k).1 b
      exact ⟨⟨(Φ k).2, stab_iff_conj h1 h2 (hc k) (hL e f hP) (loc' e f hP) ((suppF_iff f (Φ k).2).1 b') a,
        fun v hv => absurd hv (Finset.notMem_empty v)⟩, b'⟩
    · rintro ⟨⟨-, a, -⟩, b⟩
      have b' := (hS k).2 b
      exact ⟨⟨k.2, stab_iff_conj h2 h1 (hc' k) (lat_inv h1 (hL e f hP)) (loc e f hP) ((suppF_iff f k.2).1 b') a,
        fun v hv => absurd hv (Finset.notMem_empty v)⟩, b'⟩
end GlobalTheory.SphTrans
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
namespace GlobalTheory.SphTrans
open GlobalTheory.HeckeTrans
variable {D : D7}
set_option maxHeartbeats 800000
theorem sphOp_iff : ∀ {D : D7} (V V' : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (β' : GL (Fin V'.rank) (Lev.EAf D)) (Pg : Finset (Pl D.host.E)) (j : Matrix (Fin V'.rank) (Fin V.rank) (Lev.EAf D)) (Φ : GfC V ≃ₜ* GfC V') (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)) (N N' : ℕ), IsBaseFrame V β Λ N → IsBaseFrame V' β' Λ' N' → GlobalTheory.CuspMult.IsFinIso V V' β β' Pg j Φ → ∀ (P : Pl D.host.E), ((N : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ((N' : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ∀ (d : List ℤ) (B : Finset (GfC V)), GlobalTheory.Hk3.SphOp V P d (B.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ GlobalTheory.Hk3.SphOp V' P d ((B.map Φ.toEquiv.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  intro D V V' β β' Pg j Φ Λ Λ' N N' hB hB' hI P hN hN' d B
  obtain ⟨hr, u, hu, -⟩ := hI.frame
  obtain ⟨⟨j', h1, h2⟩, hlat⟩ := frame_inv (Formalism.L2.Herm.intAf D.host.F D.host.E) β β' (finCongr hr)
    (intGL D.host.F D.host.E V'.rank u) u.val (u⁻¹).val rfl rfl j hu
  have h1' := map_mul_one (unswap D) h1
  have h2' := map_mul_one (unswap D) h2
  have hc : ∀ g : GfC V, HMul.hMul (finMat D.sp.cm.sig V'.gram (Φ g : GA D V')) (j.map (unswap D)) =
      HMul.hMul (j.map (unswap D)) (finMat D.sp.cm.sig V.gram (g : GA D V)) := fun g => by
    have hc := map_conj (unswap D) (hI.conj g)
    rwa [finE_unswap, finE_unswap] at hc
  obtain ⟨-, -, T3, -⟩ := GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V
  have hff : ∀ e f, IsPrimeIdem P e f → f * f = f := fun e f h => (T3 P e f h).1
  have hL : ∀ e f, IsPrimeIdem P e f → ∀ y, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V ↔
      finPart D f • (j.map (unswap D)).mulVec y ∈ Formalism.L2.NTheta.LamHat V' := by
    intro e f he y
    refine ((lamHat_loc V β Λ N hB hN he (hff e f he) y).2.trans (hlat _)).trans
      (Iff.trans ?_ (lamHat_loc V' β' Λ' N' hB' hN' he (hff e f he) _).2.symm)
    rw [mulVec_map_inv (unswap D) (swapAE D) swap_unswap]
  have loc : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V, finPart D f • y ∈ Formalism.L2.NTheta.LamHat V :=
    fun e f he y => (lamHat_loc V β Λ N hB hN he (hff e f he) y).1
  have loc' : ∀ e f, IsPrimeIdem P e f → ∀ y ∈ Formalism.L2.NTheta.LamHat V', finPart D f • y ∈ Formalism.L2.NTheta.LamHat V' :=
    fun e f he y => (lamHat_loc V' β' Λ' N' hB' hN' he (hff e f he) y).1
  have hRR : ∀ k : GfC V, (k : GA D V) ∈ B.map ⟨Subtype.val, Subtype.val_injective⟩ ↔
      (Φ k : GA D V') ∈ (B.map Φ.toEquiv.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩ := fun k =>
    (Finset.mem_map' (⟨Subtype.val, Subtype.val_injective⟩ : GfC V ↪ GA D V)).trans
      ((Finset.mem_map' Φ.toEquiv.toEmbedding).symm.trans
        (Finset.mem_map' (⟨Subtype.val, Subtype.val_injective⟩ : GfC V' ↪ GA D V')).symm)
  constructor
  · refine transfer hr.symm _ _ h1' h2' Φ.toMulEquiv hc hL loc loc' (fun k hk => ?_) hRR
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hk
    exact g.2
  · refine transfer hr _ _ h2' h1' Φ.toMulEquiv.symm (fun g => ?_) (fun e f he => lat_inv h1' (hL e f he)) loc' loc
      (fun k hk => ?_) (fun k => ?_)
    · obtain ⟨g, rfl⟩ := Φ.toMulEquiv.surjective g
      rw [MulEquiv.symm_apply_apply]
      exact conj_inv h1' h2' (hc g)
    · obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hk
      exact g.2
    · obtain ⟨g, rfl⟩ := Φ.toMulEquiv.surjective k
      rw [MulEquiv.symm_apply_apply]
      exact (hRR g).symm
end GlobalTheory.SphTrans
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} (V V' : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (β' : GL (Fin V'.rank) (Lev.EAf D)) (Pg : Finset (Pl D.host.E)) (j : Matrix (Fin V'.rank) (Fin V.rank) (Lev.EAf D)) (Φ : GfC V ≃ₜ* GfC V') (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin V'.rank → D.host.E)) (N N' : ℕ), IsBaseFrame V β Λ N → IsBaseFrame V' β' Λ' N' → GlobalTheory.CuspMult.IsFinIso V V' β β' Pg j Φ → ∀ (P : Pl D.host.E), ((N : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ((N' : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal → ∀ (d : List ℤ) (B : Finset (GfC V)), GlobalTheory.Hk3.SphOp V P d (B.map ⟨Subtype.val, Subtype.val_injective⟩) ↔ GlobalTheory.Hk3.SphOp V' P d ((B.map Φ.toEquiv.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩) := by
  first | exact @GlobalTheory.SphTrans.sphOp_iff | exact GlobalTheory.SphTrans.sphOp_iff | (intros; apply GlobalTheory.SphTrans.sphOp_iff <;> assumption)
