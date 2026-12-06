-- Prove2me | solution 2 for GlobalTheory.LocOver.TermLat.datum_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:53:04.058922+00:00
-- url     : https://prove2.me/submissions/f262aff2-0589-4760-bbc1-bf5c8966f671

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameCoordinatesTransportInnerLattices
import Definitions.hex_e4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportInnerLattices
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_2a.hex_4e.Thm_GlobalTheory_HL_CoordUnip_grp_apply
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_5b.hex_0e.Thm_GlobalTheory_HL_FrameOnto_exists_matrix
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_HL_StdLat_stdLat_spec
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_HL_TermBasic_isSD_smul
import Theorems.hex_83.hex_e8.Thm_GlobalTheory_HL_TermBasic_mem_smul
import Theorems.hex_86.hex_eb.Thm_GlobalTheory_HL_TermBasic_trace_smul
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_LocOver_TermLat_change_of
import Theorems.hex_cd.hex_1b.Thm_GlobalTheory_LocOver_TermLat_dl_change
import Theorems.hex_49.hex_87.Thm_GlobalTheory_LocOver_TermLat_frame_of
import Theorems.hex_c4.hex_49.Thm_GlobalTheory_LocOver_TermLat_lset_of
import Theorems.hex_37.hex_af.Thm_GlobalTheory_LocOver_TermLat_selfDual_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
private theorem e_mem_lat_iff {P : FPair H r} {S : Frames M.L r k} (c : Coord P S) (Λ : Submodule M.L.O V) (v : V) :
    c.e v ∈ c.lat Λ ↔ v ∈ Λ := by
  constructor
  · intro h
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.1 h
    rwa [← c.e.injective hwv]
  · intro h
    exact Submodule.mem_map.2 ⟨v, h, rfl⟩
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
private theorem lat_img_eq_grp_smul_lat (c : Coord P S) (m : V ≃ₗ[E] V) (Λ : Submodule M.L.O V) :
    c.lat (img m Λ) = c.grp m • c.lat Λ := by
  ext x
  rw [TermBasic.mem_smul]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨c.e z, (e_mem_lat_iff c Λ z).2 hz, CoordUnip.grp_apply c m z⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hy
    refine Submodule.mem_map.2 ⟨m z, Submodule.mem_map.2 ⟨z, hz, rfl⟩, ?_⟩
    exact (CoordUnip.grp_apply c m z).symm
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
private theorem mem_isomG_of_mem_Nof_frames {S : Frames M.L r k} (g : Fin (r + 1) → S.V) {m : S.GLV} (hm : m ∈ S.Nof g) :
    m ∈ isomG M.L S.Hm := by
  simp only [Frames.Nof, Subgroup.mem_inf] at hm
  exact hm.1.1
end Coordinates
end GlobalTheory.LocOver.TermLat
end
end
section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
section Coordinates
variable {P : FPair H r} {S : Frames M.L r k} (c : Coord P S)
theorem term_over (hM : M.OK) (c : Coord P S) (hP : P.RelG (theta M)) (d : Datum P) (t : Term V M r)
    (ht : IsTermOver P d t) :
    H.IsTerm t ∧ (d.L : Set (H.Wb P.A.f)) = H.Lset t.abelian₂ P.A.f ∧
      (d.L' : Set (H.Wb P.B.f)) = H.Lset t.abelian₂ P.B.f := by
  haveI := hM.loc
  haveI := hM.char0
  unfold LocNG.FPair.RelG at hP
  obtain ⟨-, hD, hG, -, -, -, hN⟩ := hP
  unfold LocNG.FPair.NormsOK at hN
  obtain ⟨hTA, hA0, hTB, hB0, hNg⟩ := hN
  unfold IsTermOver at ht
  obtain ⟨hT, hT', ⟨n, hn, hfA, hLam⟩, ⟨n', hn', hfB, hLam'⟩, hgg⟩ := ht
  have tr := CoordUnip.transport M hM H r k P S c
  have trA := CoordInnerFst.transport M hM H r k P S c
  have trB := CoordInnerSnd.transport M hM H r k P S c
  have hli := (FrameBasic.main M.L r k S).1
  have hnS : c.grp n ∈ S.Nof S.f := (tr.2.1 n).1 hn
  have hnS' : c.grp n' ∈ S.Nof S.f' := (tr.2.2.1 n').1 hn'
  have hinA : S.IsInner S.f S.es (c.inn P.A.f d.L) := (trA.2.1 d.L).1 d.hL
  have hinB : S.IsInner S.f' S.es' (c.inn P.B.f d.L') := (trB.2.1 d.L').1 d.hL'
  have spA := StdLat.stdLat_spec M.L r k S S.f S.es (Or.inl ⟨rfl, rfl⟩) _ hinA
  have spB := StdLat.stdLat_spec M.L r k S S.f' S.es' (Or.inr ⟨rfl, rfl⟩) _ hinB
  have hlatA : c.lat t.abelian₂ = c.grp n • S.stdLat S.f S.es (c.inn P.A.f d.L) := by
    rw [hLam, lat_img_eq_grp_smul_lat, trA.2.2.2 d.L]
  have hlatB : c.lat t.abelian₂ = c.grp n' • S.stdLat S.f' S.es' (c.inn P.B.f d.L') := by
    rw [hLam', lat_img_eq_grp_smul_lat, trB.2.2.2 d.L']
  have hgA : ∀ a (j : Fin r), hf M.L S.Hm (S.f a) (S.f j.castSucc) = 0 := fun a j => by
    rw [S.gram]
    exact if_neg fun h => (Fin.castSucc_lt_last j).ne h.2
  have hgB : ∀ a (j : Fin r), hf M.L S.Hm (S.f' a) (S.f' j.castSucc) = 0 := fun a j => by
    rw [S.gram']
    exact if_neg fun h => (Fin.castSucc_lt_last j).ne h.2
  have hfrA : H.IsFrame t.abelian₂ r t.f t.T := by
    rw [hfA, hT]
    exact frame_of c P.A S.f c.f_eq hgA (by simpa using hli.comp Sum.inl Sum.inl_injective) n hnS t.abelian₂
      (fun x => by rw [hlatA]; exact TermBasic.trace_smul hgA hnS (spA.2.1 (r + 1) le_rfl) x) hTA hA0
  have hfrB : H.IsFrame t.abelian₂ r t.f' t.T' := by
    rw [hfB, hT']
    exact frame_of c P.B S.f' c.f'_eq hgB (by simpa using hli.comp Sum.inr Sum.inr_injective) n' hnS' t.abelian₂
      (fun x => by rw [hlatB]; exact TermBasic.trace_smul hgB hnS' (spB.2.1 (r + 1) le_rfl) x) hTB hB0
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := FrameOnto.exists_matrix S S.f S.T S.gram (c.grp n) hnS
  obtain ⟨s', ⟨hs0', hs1'⟩, hs'⟩ := FrameOnto.exists_matrix S S.f' S.T' S.gram' (c.grp n') hnS'
  have hDl : ∀ l, H.Dl t.f t.f' l = H.Dl P.A.f P.B.f l := fun l =>
    dl_change P.A.f P.B.f t.f t.f' s s' hs0 hs1 hs0' hs1'
      (fun j => by rw [hfA]; exact change_of c P.A S.f c.f_eq n s hs j)
      (fun j => by rw [hfB]; exact change_of c P.B S.f' c.f'_eq n' s' hs' j) l
  refine ⟨?_, ?_, ?_⟩
  · unfold HermSp.IsTerm
    refine ⟨?_, hfrA, hfrB, ?_, ?_, ?_⟩
    · exact selfDual_of c t.abelian₂ (by rw [hlatA]; exact TermBasic.isSD_smul S (mem_isomG_of_mem_Nof_frames S.f hnS) spA.1)
    · rw [hDl]
      exact hD
    · rw [show H.Gdet t.f t.f' t.T t.T' = H.Gdet P.A.f P.B.f P.A.T P.B.T by
        simp only [HermSp.Gdet, hDl, hT, hT']]
      exact hG
    · intro g hg
      obtain ⟨hu, hc⟩ := hNg g hg
      refine ⟨?_, ?_, (hgg g hg).1⟩
      · rw [hT, hT']
        exact hu
      · rw [hT, hT']
        exact hc
  · exact lset_of c P.A.f S.f S.es tr.2.2.2.2.2.1 tr.2.2.2.2.2.2.2.1 d.L t.abelian₂ n hnS hlatA spA.2.2
  · exact lset_of c P.B.f S.f' S.es' tr.2.2.2.2.2.2.1 tr.2.2.2.2.2.2.2.2 d.L' t.abelian₂ n' hnS' hlatB spB.2.2
end Coordinates
end GlobalTheory.LocOver.TermLat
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
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.TermLat
open GlobalTheory.HL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
theorem solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r : ℕ), ∀ (k : ℕ) (P : FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (theta M) → (∀ (d : Datum P) (t : Term V M r), IsTermOver P d t → H.IsTerm t ∧ (d.L : Set (H.Wb P.A.f)) = H.Lset t.abelian₂ P.A.f ∧ (d.L' : Set (H.Wb P.B.f)) = H.Lset t.abelian₂ P.B.f) ∧ ∀ (d d' : Datum P) (t t' : Term V M r), IsTermOver P d t → IsTermOver P d' t' → H.Lset t.abelian₂ P.A.f = H.Lset t'.abelian₂ P.A.f → H.Lset t.abelian₂ P.B.f = H.Lset t'.abelian₂ P.B.f → (∀ g, M.split = some g → H.iotaGraph g ⟨t.abelian₂, P.A.f, P.B.f, t.T, t.T'⟩ = H.iotaGraph g ⟨t'.abelian₂, P.A.f, P.B.f, t'.T, t'.T'⟩) → d = d' := by
  intro F _ _ _ E _ _ _ _ M hM V _ _ H r k P hdim hP
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hdim hP
  refine ⟨fun d t ht => term_over hM c hP d t ht, ?_⟩
  intro d d' t t' ht ht' hA hB hio
  obtain ⟨-, hdA, hdB⟩ := term_over hM c hP d t ht
  obtain ⟨-, hdA', hdB'⟩ := term_over hM c hP d' t' ht'
  have h1 : d.L = d'.L := SetLike.coe_injective (by rw [hdA, hdA', hA])
  have h2 : d.L' = d'.L' := SetLike.coe_injective (by rw [hdB, hdB', hB])
  have h3 : d.io = d'.io := by
    cases hs : M.split with
    | none => rw [d.io_L hs, d'.io_L hs]
    | some g =>
      have e1 := ht
      have e2 := ht'
      unfold IsTermOver at e1 e2
      rw [← (e1.2.2.2.2 g hs).2, ← (e2.2.2.2.2 g hs).2]
      exact hio g hs
  rcases d with ⟨L1, L1', hL1, hL1', io1, hio1⟩
  rcases d' with ⟨L2, L2', hL2, hL2', io2, hio2⟩
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl
