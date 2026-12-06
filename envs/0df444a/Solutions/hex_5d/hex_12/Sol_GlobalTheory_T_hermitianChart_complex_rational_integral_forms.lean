-- Prove2me | solution 1 for GlobalTheory.T.hermitianChart_complex_rational_integral_forms
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:56:51.561901+00:00
-- url     : https://prove2.me/submissions/4bbcee9c-4dfd-413b-80bc-e717d8300e73

import Mathlib
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_de.hex_9c.Thm_Formalism_L2_Forms_delSq_shW
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
import Theorems.hex_21.hex_a4.Thm_GlobalTheory_LvT_Built_ValLat_mem_closure_iff
import Theorems.hex_49.hex_17.Thm_GlobalTheory_LvT_Inh_resChar_mem_plEq
import Theorems.hex_49.hex_94.Thm_GlobalTheory_Mem_Col2_BwLat_fnOf_eq
import Theorems.hex_62.hex_87.Thm_GlobalTheory_Mem_Col2_BwLat_isBasisAt_of_isLocBasis
import Theorems.hex_79.hex_53.Thm_GlobalTheory_Mem_Col2_BwLat_mem_localization_delAtr_fn
import Theorems.hex_cd.hex_b3.Thm_GlobalTheory_Mem_Col2_BwLat_mem_localization_latticeOf
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_2f.hex_ca.Thm_GlobalTheory_Mem_Col2_IsPtOf_of_extTo
import Theorems.hex_1e.hex_6e.Thm_GlobalTheory_Mem_Col2_RatMove_isPtOf_ratAd
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_9f.hex_92.Thm_GlobalTheory_Mem_Col2_ValTie_RatPol_shW
import Theorems.hex_02.hex_d7.Thm_GlobalTheory_Mem_Col2_ValTie_dualSet_std
import Theorems.hex_45.hex_97.Thm_GlobalTheory_Mem_Col2_ValTie_exists_embF_iff
import Theorems.hex_6e.hex_98.Thm_GlobalTheory_Mem_Col2_ValTie_lev_part_smul
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_Mem_Col2_ValTie_mem_fiC_iff
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_Mem_Col2_ValTie_mem_valC_comp
import Theorems.hex_01.hex_4c.Thm_GlobalTheory_Mem_Col2_ValTie_stab_inv_iff
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.Col2.BwLat GlobalTheory.LvT.Built.ValLat Formalism.HermitianLatticesTheory GlobalTheory.Mem.Col2.ValTie
set_option maxHeartbeats 2000000
theorem val_tied : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (bad : Set (HeightOneSpectrum (𝓞 B.host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))) (eY : (I.chain l u a).Y i ≃ Formalism.L2.Forms.Fr (I.rec7 l Z) i hi), I.ReadsK l Z u a i hi chOf K → I.IdY l Z u a i hi eY → ValuationCompatibleChart (D := (I.rec7 l Z)) (I.fm l u a) eY (fun _ => True) chOf (lat := fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) K := by
  intro B X I hI hP l Z u a i hi bad Ch chOf K eY hK hY
  obtain ⟨k, hR⟩ := hK
  obtain ⟨hG, -, hc⟩ := (spaces_in_coordinates I hI hP l Z).2.2.2 i hi
  have hL := (hc u a).1
  have hlam : lamTG (D := I.rec7 l Z) (I.fm l u a) i = GlobalTheory.Mem.Col2.lamT (B.hcW u) i := by
    funext τ
    show Formalism.L2.Forms.shW (Examples₂.lamOf (B.hcW u τ) i) ((i * (B.R.t + 1) / 2 : ℕ) : ℤ) =
      GlobalTheory.Mem.Col2.shW (Examples₂.lamOf (B.hcW u τ) i) (-((i : ℤ) * (((B.R.t + 1) / 2 : ℕ) : ℤ)))
    obtain ⟨k, hk⟩ := B.R.t_odd
    have e1 : (B.R.t + 1) / 2 = k + 1 := by omega
    have e2 : i * (B.R.t + 1) / 2 = i * (k + 1) := by
      rw [show B.R.t + 1 = (k + 1) * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
    unfold Formalism.L2.Forms.shW GlobalTheory.Mem.Col2.shW
    congr 1
    funext j
    rw [e1, e2, Nat.cast_mul, sub_eq_add_neg]
  have hemb : Formalism.L2.Forms.embT (I.rec7 l Z) = embAt B.embLL B.fields.emb := by
    funext τ
    ext y
    show B.host.φ₀ _ = _
    rw [← B.embE_φ₀]
    rfl
  have hYs : ∀ z, (eY.symm z).1 = z.1 := fun z => (hY (eY.symm z)).symm.trans (congrArg Subtype.val (eY.apply_symm_apply z))
  refine ⟨fun φ => ?_, fun φ => ?_, fun w _ x => ?_⟩
  · have hchi : ∀ (c : (I.stp u a i).Cl) (s : (I.stp u a i).Stab c) (κ : (K (chOf c)).lev.U),
        (fun g y x : GA B (B.R.N i) => y = g * y * x) (bc (inclE (F := B.host.F) (FiniteAdeleRing (𝓞 B.host.F) B.host.F))
          ((I.stp u a i).gam c.1 s.1)) ((K (chOf c)).y ⟨c, rfl⟩).1 κ.1 →
        ((K (chOf c)).lev.chi κ : ℂ) = B.embLL ((I.stp u a i).chr c.1 s.1 : B.LLˣ) := by
      intro c s κ hy
      have h0 := (hR.pt c).of_extTo (I.Q_subset_SQ a) ((LevTwist.levOk_twists B X I hI).2.1.mono_right (I.Q_subset_SQ a))
      have h1 := RatMove.isPtOf_ratAd _ _ B.sp.cm _ _ _ _ s.1.1⁻¹ _ _ h0
      have h2 := lev_part_smul _ _ s.1 ((I.stp u a i).rep c).1.1 (congrArg (fun q => q.1.1) s.2)
      have h3 : ∀ g y x k : GA B (B.R.N i), y = g * y * x → g⁻¹ * (y * k) = y * x * k := fun g y x k h => by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← h]
      have h4 : ratAd B.host.F (s.1.1⁻¹ : UF B.host.E (B.R.N i)) = (bc (inclE (F := B.host.F) (FiniteAdeleRing (𝓞 B.host.F) B.host.F))
          ((I.stp u a i).gam c.1 s.1))⁻¹ := by
        rw [ratAd, map_inv, map_inv]
        rfl
      rw [h4, h3 _ _ _ _ hy, ← h2] at h1
      exact hR.chr c κ (1, s.1.2) (map_one (ufGL B.fields.E (B.R.N i))) h1
    have key : ∀ c : (I.stp u a i).Cl,
        (φ c ∈ ValC (Gr B.fields.emb B.embLL (B.R.N i)) (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) ∧
          ∀ g : (I.stp u a i).Stab c, (I.stp u a i).tr B.fields.emb B.embLL c.1 g.1 (φ c) = φ c) ↔ _ := fun c =>
      and_congr (mem_valC_comp (G' := gramC (gramN (I.rec7 l Z) i hi) (Formalism.L2.Forms.embT (I.rec7 l Z))) hlam (φ c) eY.symm hYs).symm
        (stab_inv_iff (E := B.host.E) (F := B.host.F) (sg := sigD (I.rec7 l Z)) (J := gramN (I.rec7 l Z) i hi) (I.stp u a i) B.fields.emb B.embLL c
          (K (chOf c)).lev hemb ((K (chOf c)).y ⟨c, rfl⟩).1
          ((K (chOf c)).stabI ⟨c, rfl⟩) (hR.stab c) ((K (chOf c)).stabI_range ⟨c, rfl⟩) (hchi c) (φ c) eY.symm hYs)
    constructor
    · intro h β
      refine (mem_fiC_iff _ _ _ _ (K β).y_bij _).2 ?_
      rintro ⟨c, rfl⟩
      exact (key c).1 (h c)
    · intro h c
      exact (key c).2 ((mem_fiC_iff _ _ _ _ (K (chOf c)).y_bij _).1 (h (chOf c)) ⟨c, rfl⟩)
  · have hrat : RatPol B.embLL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) = RatSpan (I.rec7 l Z) ((I.fm l u a).lam i) := by
      rw [← hlam]
      exact RatPol_shW B.embLL ((I.fm l u a).lam i) fun _ => ((i * (B.R.t + 1) / 2 : ℕ) : ℤ)
    refine (exists_embF_iff (I.stp u a i) B.fields.emb B.embLL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) ((l.fmL u a).fam i) φ).trans
      (and_congr_right fun _ => forall_congr' fun c => ?_)
    rw [hrat]
    refine exists_congr fun P => and_congr_right fun _ => funext_iff.trans (forall_congr' fun z => ?_)
    exact Eq.congr_right (fnOf_eq (congrArg shiftOf hlam.symm) (fun _ => rfl) _ _ _ (hY z).symm)
  · change HeightOneSpectrum (𝓞 B.fields.K) at w
    have hp := (I.rec7 l Z).what₂.places.resChar_prime w
    have hd : ∀ c, dualSet (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) i hi)
        (latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) = SetLike.coe ((I.stp u a i).rep c).1.1.deco.1.Lsh := by
      intro c
      have h1 := dualSet_std (E := B.host.E) (sigD (I.rec7 l Z)).toRingHom (fun x => rfl) ((I.stp u a i).rep c).1.1.deco.1.L
      exact (congrArg₂ (dualSet _) hG (hL c)).trans h1
    have hint : ∀ P, P ∈ Formalism.L2.Forms.IntSpan (I.rec7 l Z) w ((I.fm l u a).lam i) ↔
        ∃ z₀ ∈ localization₂ w.asIdeal (delStd B.LL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i)), P = MvPolynomial.map B.embLL z₀ := by
      intro P
      have h := mem_closure_iff (I.rec7 l Z).what₂.embLL ((I.rec7 l Z).plEq w) (intW (I.rec7 l Z).what₂.places w)
        ((I.rec7 l Z).val_nonneg_iff w) (lamTG (D := I.rec7 l Z) (I.fm l u a) i) P
      simp only [lamTG, delSq_shW] at h
      rw [← hlam]
      exact h
    have hfin : Finite (I.stp u a i).Cl := by
      have := ((l.ch u a).step i).fin_orb
      exact Finite.instSigma
    have h1 : x ∈ (I.fm l u a).S i w ↔ ∀ c, x.1 c ∈ localization₂ w.asIdeal
        (delAtr B.fields.emb (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) ((I.stp u a i).rep c).1.1.deco.1.Lsh) :=
      ((I.rec7 l Z).mem_locW_iff w _ x).trans
        (mem_localization_latticeOf (I.stp u a i) B.fields.emb (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) ((l.fmL u a).fam i) _ w x)
    refine h1.trans (forall_congr' fun c => ?_)
    have l1 := ((I.stp u a i).rep c).1.1.deco.2.Lsh_lattice
    have hbel : ∀ τ, (((I.rec7 l Z).what₂.places.resChar w : ℕ) : 𝓞 B.fields.E) ∈ (bcBelow (B.fields.emb τ) w).asIdeal := fun τ => by
      show bcO (B.fields.emb τ) _ ∈ w.asIdeal
      rw [map_natCast]
      exact GlobalTheory.LvT.Inh.resChar_mem_plEq (I.rec7 l Z) w
    have key : ∀ Bm : GL (Fin (B.R.N i)) B.host.E,
        Formalism.L2.Forms.IsLocBasis ((I.rec7 l Z).what₂.places.resChar w) (((I.stp u a i).rep c).1.1.deco.1.Lsh : Set _) Bm →
        (x.1 c ∈ localization₂ w.asIdeal
          (delAtr B.fields.emb (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) ((I.stp u a i).rep c).1.1.deco.1.Lsh) ↔
        ∃ P ∈ Formalism.L2.Forms.IntSpan (I.rec7 l Z) w ((I.fm l u a).lam i), ∀ z, (I.fm l u a).emb i x c z =
          fnOf _ (shiftOf (lamTG (D := I.rec7 l Z) (I.fm l u a) i))
            (atInf (Formalism.L2.Forms.embT (I.rec7 l Z)) (Bm⁻¹ : GL (Fin (B.R.N i)) B.host.E).1) P (eY z)) := by
      intro Bm hB
      refine (mem_localization_delAtr_fn B.fields.emb B.embLL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) w l1 (fun _ => Bm)
        (fun τ => isBasisAt_of_isLocBasis hp _ (hbel τ) hB) (x.1 c)).trans ?_
      constructor
      · rintro ⟨z, hz, e⟩
        refine ⟨_, (hint _).2 ⟨z, hz, rfl⟩, fun y => (congrFun e y).trans ?_⟩
        exact fnOf_eq (congrArg shiftOf hlam.symm) (fun τ => congrArg (fun e => atInf e _ τ) hemb.symm) _ _ _ (hY y).symm
      · rintro ⟨P, hP, e⟩
        obtain ⟨z, hz, rfl⟩ := (hint P).1 hP
        refine ⟨z, hz, funext fun y => (e y).trans ?_⟩
        exact fnOf_eq (congrArg shiftOf hlam) (fun τ => congrArg (fun e => atInf e _ τ) hemb) _ _ _ (hY y)
    constructor
    · intro h Bm hB
      rw [hd c] at hB
      exact (key Bm hB).1 h
    · intro h
      have : Fact ((I.rec7 l Z).what₂.places.resChar w).Prime := ⟨hp⟩
      obtain ⟨Bm, hB⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis ((I.rec7 l Z).what₂.places.resChar w) B.host.E _ l1.fg l1.span_eq_top
      exact (key Bm hB).2 (h Bm (by rw [hd c]; exact hB))
end GlobalTheory.Mem.Col2.TC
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
theorem solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (bad : Set (HeightOneSpectrum (𝓞 B.host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch) (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1) (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))) (eY : (I.chain l u a).Y i ≃ Formalism.L2.Forms.Fr (I.rec7 l Z) i hi), I.ReadsK l Z u a i hi chOf K → I.IdY l Z u a i hi eY → ValuationCompatibleChart (D := (I.rec7 l Z)) (I.fm l u a) eY (fun _ => True) chOf (lat := fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c)) K := by
  first | exact @GlobalTheory.Mem.Col2.TC.val_tied | exact GlobalTheory.Mem.Col2.TC.val_tied | (intros; apply GlobalTheory.Mem.Col2.TC.val_tied <;> assumption)
