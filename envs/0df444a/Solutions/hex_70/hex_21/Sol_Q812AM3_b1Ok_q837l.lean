-- Prove2me | solution 1 for Q812AM3.b1Ok_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T16:19:31.500148+00:00
-- url     : https://prove2.me/submissions/83a72854-5257-46d8-8939-bef7c6f057db

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_77.hex_e3.Thm_Q812AM3_AC_hlt_q837l
import Theorems.hex_21.hex_61.Thm_Q812AM3_AC_mb_q837l
import Theorems.hex_5e.hex_a3.Thm_Q812AM3_AC_os_q837l
import Theorems.hex_dd.hex_79.Thm_Q812AM3_AC_short_q837l
import Theorems.hex_2c.hex_3c.Thm_Q812AM3_AC_si_q837l
import Theorems.hex_02.hex_02.Thm_Q812AM3_AC_sp80_q837l
import Theorems.hex_98.hex_40.Thm_Q812AM3_AC_stk_q837l
import Theorems.hex_7a.hex_e0.Thm_Q812AM3_AC_w336Rw_q837l
import Theorems.hex_07.hex_3d.Thm_Q812AM3_AC_win336_q837l
import Theorems.hex_09.hex_e7.Thm_Q812AM3_alB_nat_q837l
import Theorems.hex_07.hex_2f.Thm_Q812AM3_canMap_none_q837l
import Theorems.hex_90.hex_18.Thm_Q812AM3_countPerm_all_q837l
import Theorems.hex_b4.hex_19.Thm_Q812AM3_ctxB_q837l
import Theorems.hex_7b.hex_c1.Thm_Q812AM3_ctx_rw_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l
import Theorems.hex_63.hex_1a.Thm_Q812AM3_fB_nat_q837l
import Theorems.hex_28.hex_17.Thm_Q812AM3_fM_rd_q837l
import Theorems.hex_0e.hex_d2.Thm_Q812AM3_fM_rwN_q837l
import Theorems.hex_f9.hex_26.Thm_Q812AM3_fM_wrote_q837l
import Theorems.hex_91.hex_50.Thm_Q812AM3_fR_hi_q837l
import Theorems.hex_67.hex_15.Thm_Q812AM3_inR_cases_q837l
import Theorems.hex_41.hex_af.Thm_Q812AM3_inR_sub_q837l
import Theorems.hex_43.hex_3f.Thm_Q812AM3_inRange_add_q837l
import Theorems.hex_b6.hex_7e.Thm_Q812AM3_isRw_of_lazy_q837l
import Theorems.hex_13.hex_ae.Thm_Q812AM3_lazy_dflt_q837l
import Theorems.hex_d2.hex_34.Thm_Q812AM3_mzM_out_q837l
import Theorems.hex_c9.hex_bb.Thm_Q812AM3_mz_cells_in_q837l
import Theorems.hex_9c.hex_03.Thm_Q812AM3_mz_cells_out_q837l
import Theorems.hex_16.hex_82.Thm_Q812AM3_mz_perm_in_q837l
import Theorems.hex_7f.hex_20.Thm_Q812AM3_mz_rd_in_q837l
import Theorems.hex_d4.hex_2c.Thm_Q812AM3_mz_vm_in_q837l
import Theorems.hex_0b.hex_38.Thm_Q812AM3_nimg_page_q837l
import Theorems.hex_90.hex_03.Thm_Q812AM3_np_inMetaArea_q837l
import Theorems.hex_f8.hex_e6.Thm_Q812AM3_r28_img_q837l
import Theorems.hex_a9.hex_55.Thm_Q812AM3_r28_mut_q837l
import Theorems.hex_a0.hex_31.Thm_Q812AM3_r28_set_q837l
import Theorems.hex_03.hex_30.Thm_Q812AM3_r28_toNat_q837l
import Theorems.hex_1a.hex_fb.Thm_Q812AM3_r398_img_q837l
import Theorems.hex_a1.hex_9e.Thm_Q812AM3_r398_set_q837l
import Theorems.hex_98.hex_04.Thm_Q812AM3_r398_toNat_q837l
import Theorems.hex_83.hex_da.Thm_Q812AM3_rM1_rd_q837l
import Theorems.hex_ba.hex_34.Thm_Q812AM3_rM1_wrote_q837l
import Theorems.hex_4a.hex_16.Thm_Q812AM3_slowTail_q837l
import Theorems.hex_35.hex_92.Thm_Q812AM3_sub_inR_q837l
import Theorems.hex_7f.hex_b0.Thm_Q812AM3_thr64_q837l
import Theorems.hex_71.hex_63.Thm_Q812AM3_top_rw_q837l
import Theorems.hex_53.hex_df.Thm_Q812AM3_u64_same_q837l
import Theorems.hex_c2.hex_6f.Thm_Q812AM3_u64_w64_q837l
import Theorems.hex_66.hex_73.Thm_Q812AM3_uhi_q837l
import Theorems.hex_ee.hex_41.Thm_Q812AM3_unf_cells_out_q837l
import Theorems.hex_69.hex_3c.Thm_Q812AM3_unf_perm_in_q837l
import Theorems.hex_9c.hex_8e.Thm_Q812AM3_win50_set_q837l
import Theorems.hex_5c.hex_ef.Thm_Q812AM3_x_lsr12_0_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
import Theorems.hex_47.hex_91.Thm_Q812L2_allPerm_congr_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l
import Theorems.hex_5a.hex_40.Thm_Q812L2_x_b_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZF
/-!
# q812 `__malloc_alloc_meta` (Brief R): helpers for the `mmap` branch's `TailH`

`bytes_tr'` (bytes kept with permissions and metadata kept on the read-write bytes),
`u64_same`, `ctxW_cases`, `inR_sub` / `sub_inR` (ranges against `(a - x).toNat`), `getElem_snoc`,
`mArgs` (the new page and reservation of the branch).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem bytes_tr' {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (hP : ∀ x, IsRw m x → m'.perm x = m.perm x) (hV : ∀ x, IsRw m x → m'.vmMeta x = m.vmMeta x)
    (hR : ∀ i, i < bs.length → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt m' a bs := fun i hi =>
  ⟨Q772.isRw_congr_q837l ⟨hP _ (h i hi).1, hV _ (h i hi).1⟩ (h i hi).1, (hR i hi).trans (h i hi).2⟩

end Q812AM3
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZP
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area's tail

`b1Ok`: at `0x100bd28` after the first area's `brk(B0 + 8192)` and the `MAP_FIXED` `PROT_NONE`
guard page `[B0, B0 + 4096)` (`B0 = alB brkStart`): `ctx.avail_meta_area_count := 1`,
`ctx.brk := B0 + 8192`, `b 0x100bdcc`, then `slowTail` with the new page `B0 + 4096` (`b1Args`),
the reservations unchanged and `NR = [B0, B0 + 8192)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML sSt_q837l)
open Q812CI (mmRegsI)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

set_option maxHeartbeats 4000000 in
theorem b1Ok_q837l_oai {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb0 : p.st.ctxBrk = 0#64)
    (hG : B1G (m0M s p.st.availMetaCount false) p.st.brkStart)
    {U M : Bool → Memory} {v0 : Bool → BitVec 5 → BitVec 64} {T : Bool → State}
    (UW : ∀ b, Q772.Wrote (Win (fB (s false).sp) 0x60)
      (((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero
        (alB p.st.brkStart) 8192) (U b))
    (MW : ∀ b, Q772.Wrote (Win (fB (s false).sp) 0x60)
      (mzM ((U b).unmapNonFrozen (alB p.st.brkStart) 4096) (alB p.st.brkStart) 4096) (M b))
    (h20 : ∀ b, v0 b 20#5 = 0x1011000#64) (h21 : ∀ b, v0 b 21#5 = alB p.st.brkStart + 4096#64)
    (h22 : ∀ b, v0 b 22#5 = alB p.st.brkStart + 8192#64) (h24 : ∀ b, v0 b 24#5 = 4096#64)
    (hhi : ∀ b (j : BitVec 5), 25 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → v0 b j = (s b).regs.read j)
    (hT : ∀ b, SV (s b) (T b) 0x100bd28#64 (fB (s false).sp) (M b)
      (mmRegsI (v0 b) (b1A p.st.brkStart) (alB p.st.brkStart)) none
      (fxOs (b1Os (s b).os (alB p.st.brkStart)) ((U b).countRw (alB p.st.brkStart) 4096))) :
    TR k s T (QA env p s) := by
  have hsi := c.si_q837l
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19,
    i20, i21, i22, i23, i24, i25, i26, i27, i28⟩ := hsi
  have h80 := c.sp80_q837l
  have hstk := (c.stk_q837l false).1
  have hsp48 := (c.stk_q837l false).2.1
  unfold allocMetaStack at hstk
  have hBn : (fB (s false).sp).toNat = (s false).sp.toNat - 0x50 := fB_nat_q837l h80
  have hmb := c.mb_q837l
  have hsep := (hmb false).2.1
  have hlt := fun b => c.hlt_q837l b
  have w50 : ∀ a, InRange (fB (s false).sp) 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold InRange at h; unfold Win; rw [hBn] at h; omega
  have w50' : ∀ a, Win (s false).sp 0x50 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; omega
  have w60 : ∀ a, Win (fB (s false).sp) 0x60 a → Win (s false).sp 336 a := fun a h => by
    unfold Win at h ⊢; rw [hBn] at h; omega
  have winRw : ∀ b a, Win (s false).sp 336 a → IsRw (s b).mem a := fun b a h => (c.w336Rw_q837l b h).1
  have winNI : ∀ a, Win (s false).sp 336 a → ¬ InImage a := fun a h => (c.w336Rw_q837l false h).2
  have hms : metaShort p.st 1 = true := by simp [metaShort, hring, hc0]
  obtain ⟨-, -, hnr, hva⟩ := c.short_q837l false hms
  have hctx := fun b => (hmb b).1.1
  have hBo : (fB (s false).sp).toNat + 0x50 < 2 ^ 64 := by rw [hBn]; omega
  have hfi : ∀ y, InRange (fB (s false).sp) 0x50 y → ¬ InImage y := fun y hy => winNI y (w50 y hy)
  have W0 : ∀ b, Q772.Wrote (Win (s false).sp 336) (s b).mem (m0M s p.st.availMetaCount b) := fun b =>
    ((fM_wrote_q837l c b).mono_q837l w50').trans_q837l ((rM1_wrote_q837l hBo (fun o ho => fM_rwN_q837l c b o ho)).mono_q837l w50)
  -- the break
  obtain ⟨hma, hav', hbc⟩ := i13 hcb0
  have e1 : BRK_GUARD_GAP = 1048576 := rfl
  have e2 : USER_VA_LIMIT = 2 ^ 48 := rfl
  have e3 : PURE_MMAP_MIN_ADDR = 65536 := rfl
  rw [e3] at i10
  obtain ⟨g1, g2, g3⟩ := hG
  rw [e1, e2] at g2
  have hn := alB_nat_q837l p.st.brkStart
  have hP0 : Arm64.pageAlignUp p.st.brkStart.toNat = (alB p.st.brkStart).toNat := by
    unfold Arm64.pageAlignUp PAGE_SIZE; omega
  have hal : (alB p.st.brkStart).toNat % 4096 = 0 := by omega
  have eB4 : (alB p.st.brkStart + 4096#64).toNat = (alB p.st.brkStart).toNat + 4096 :=
    toNat_add_ofNat_q837l _ _ (by omega)
  have eB8 : (alB p.st.brkStart + 8192#64).toNat = (alB p.st.brkStart).toNat + 8192 :=
    toNat_add_ofNat_q837l _ _ (by omega)
  have hph : ∀ b, 8192 ≤ (s b).os.physMemAvail := fun b => by
    have := (c.short_q837l b hms).1; unfold CpuState.physMemAvail at this; omega
  have hnB : 8192 ≤ p.B := by
    have h3 : 4096 * 2 ^ (p.st.metaAllocShift + 1) ≤ p.B := hnr
    have : 2 ≤ 2 ^ (p.st.metaAllocShift + 1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ p.st.metaAllocShift + 1 by omega)
      simpa using this
    omega
  -- the new range `NR = [B0, B0 + 8192)`
  have hcm : ∀ b, (m0M s p.st.availMetaCount b).canMap (alB p.st.brkStart) (8192 + BRK_GUARD_GAP) = true :=
    fun b => by
      cases b
      · exact g3
      · show Mem.allPerm _ _ (alB p.st.brkStart) _ = true
        rw [← allPerm_congr_q837l (fun a => ((W0 false).perm a).trans
          ((c.low.2.2.2.2.1 a).trans ((W0 true).perm a).symm))]
        exact g3
  have subC : ∀ y, (y - alB p.st.brkStart).toNat < 8192 → InRange (alB p.st.brkStart) 8192 y :=
    fun y h => sub_inR_q837l (by omega) h
  have hpn0 : ∀ b y, InRange (alB p.st.brkStart) 8192 y → (m0M s p.st.availMetaCount b).perm y = none :=
    fun b y h => by
      obtain ⟨i, hi, e⟩ := inR_cases_q837l h (by omega)
      subst e; exact canMap_none_q837l (hcm b) (by rw [e1]; omega)
  have hv0 : ∀ b y, InRange (alB p.st.brkStart) 8192 y → (s b).mem.perm y = none := fun b y h => by
    rw [← (W0 b).perm]; exact hpn0 b y h
  have nrNI : ∀ y, InRange (alB p.st.brkStart) 8192 y → ¬ InImage y := fun y h =>
    nimg_page_q837l (c.ld false) (c.eok false) (fun a ha => hv0 false a ha) hal (by decide) h
  have rwNR : ∀ b y, IsRw (s b).mem y → ¬ InRange (alB p.st.brkStart) 8192 y := fun b y h hn => by
    have := h.1; rw [hv0 b y hn] at this; cases this
  have winNR : ∀ y, Win (s false).sp 336 y → ¬ InRange (alB p.st.brkStart) 8192 y := fun y h =>
    rwNR false y (winRw false y h)
  -- the memories: `m2` (`ctx.brk` written), `m3` (the break), `U`, `m5` (the guard page), `M`
  have q398 : ∀ b, Q772.RwN (m0M s p.st.availMetaCount b) (mallocCtxAddr + 0x398#64) 8 := fun b i hi =>
    Q772.isRw_congr_q837l ⟨(W0 b).perm _, (W0 b).vm _⟩
      (ctx_rw_q837l (hctx b) (Or.inl (by
        rw [show mallocCtxAddr + 0x398#64 = mallocCtxAddr + BitVec.ofNat 64 0x398 from rfl]
        exact ctx_word_q837l 0x398 i (by omega))))
  have W2 : ∀ b, Q772.Wrote R398 (m0M s p.st.availMetaCount b)
      ((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)) :=
    fun b => Q772.Wrote.w64_q837l _ r398_set_q837l (q398 b)
  -- perm, vm and bytes of the new range in `m3`
  have m3in : ∀ b y, InRange (alB p.st.brkStart) 8192 y →
      (((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero
        (alB p.st.brkStart) 8192).cells y = some (some (Perm.rw, VmMeta.defaultMeta), 0#8) := fun b y h =>
    mz_cells_in_q837l (by rw [(W2 b).perm]; exact hpn0 b y h) (inR_sub_q837l h)
  have m3out : ∀ b y, ¬ InRange (alB p.st.brkStart) 8192 y →
      (((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero
        (alB p.st.brkStart) 8192).cells y =
        ((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).cells y :=
    fun b y h => mz_cells_out_q837l (fun h' => h (subC y h'))
  -- `U` on the new range: unchanged by the stack writes
  have winNR' : ∀ y, Win (fB (s false).sp) 0x60 y → ¬ InRange (alB p.st.brkStart) 8192 y := fun y h =>
    winNR y (w60 y h)
  have m3p : ∀ b y, InRange (alB p.st.brkStart) 8192 y →
      (((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero
        (alB p.st.brkStart) 8192).perm y = some Perm.rw ∧
      (((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero
        (alB p.st.brkStart) 8192).vmMeta y = some VmMeta.defaultMeta ∧
      (((m0M s p.st.availMetaCount b).write64 (mallocCtxAddr + 0x398#64) (alB p.st.brkStart)).mapZero
        (alB p.st.brkStart) 8192).read8 y = 0#8 := fun b y h => by
    unfold Mem.perm Mem.vmMeta Mem.read8; rw [m3in b y h]; exact ⟨rfl, rfl, rfl⟩
  have Uin : ∀ b y, InRange (alB p.st.brkStart) 8192 y →
      (U b).perm y = some Perm.rw ∧ (U b).vmMeta y = some VmMeta.defaultMeta ∧ (U b).read8 y = 0#8 :=
    fun b y h => ⟨((UW b).perm y).trans (m3p b y h).1, ((UW b).vm y).trans (m3p b y h).2.1,
      ((UW b).rd y (fun w => winNR' y w h)).trans (m3p b y h).2.2⟩
  have UinP : ∀ b y, InRange (alB p.st.brkStart) 8192 y → (U b).perm y = some Perm.rw :=
    fun b y h => (Uin b y h).1
  have hcnt : ∀ b, (U b).countRw (alB p.st.brkStart) 4096 = 4096 := fun b =>
    countPerm_all_q837l 4096 _ (fun i hi => UinP b _ (inRange_add_q837l (by omega) (by omega)))
  -- the guard page `L = [B0, B0 + 4096)` in `m5`
  have m5L : ∀ b y, InRange (alB p.st.brkStart) 4096 y →
      (mzM ((U b).unmapNonFrozen (alB p.st.brkStart) 4096) (alB p.st.brkStart) 4096).perm y =
        some Perm.protNone ∧
      (mzM ((U b).unmapNonFrozen (alB p.st.brkStart) 4096) (alB p.st.brkStart) 4096).vmMeta y =
        some VmMeta.defaultMeta ∧
      (mzM ((U b).unmapNonFrozen (alB p.st.brkStart) 4096) (alB p.st.brkStart) 4096).read8 y = 0#8 :=
    fun b y h => by
      have hN : InRange (alB p.st.brkStart) 8192 y := by unfold InRange at h ⊢; omega
      have hu : ((U b).unmapNonFrozen (alB p.st.brkStart) 4096).perm y = none :=
        unf_perm_in_q837l (inR_sub_q837l h) (by rw [UinP b y hN]; rfl)
      exact ⟨mz_perm_in_q837l hu (inR_sub_q837l h), mz_vm_in_q837l hu (inR_sub_q837l h), mz_rd_in_q837l hu (inR_sub_q837l h)⟩
  have m5o : ∀ b y, ¬ InRange (alB p.st.brkStart) 4096 y →
      (mzM ((U b).unmapNonFrozen (alB p.st.brkStart) 4096) (alB p.st.brkStart) 4096).cells y = (U b).cells y :=
    fun b y h => by
      have h' : ¬ (y - alB p.st.brkStart).toNat < 4096 := fun h' => h (sub_inR_q837l (by omega) h')
      rw [mzM_out_q837l h', unf_cells_out_q837l h']
  -- the memory `M` after the call
  have pvc : ∀ {m m' : Memory} {y : BitVec 64}, m'.cells y = m.cells y →
      m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y ∧ m'.read8 y = m.read8 y := fun h => by
    unfold Mem.perm Mem.vmMeta Mem.read8; rw [h]; exact ⟨rfl, rfl, rfl⟩
  have nL : ∀ y, ¬ InRange (alB p.st.brkStart) 8192 y → ¬ InRange (alB p.st.brkStart) 4096 y :=
    fun y h h' => h (by unfold InRange at h' ⊢; omega)
  have PV : ∀ b y, ¬ InRange (alB p.st.brkStart) 8192 y →
      (M b).perm y = (s b).mem.perm y ∧ (M b).vmMeta y = (s b).mem.vmMeta y := fun b y h => by
    have c5 := pvc (m5o b y (nL y h)); have c3 := pvc (m3out b y h)
    exact ⟨((MW b).perm y).trans (c5.1.trans (((UW b).perm y).trans (c3.1.trans
        (((W2 b).perm y).trans ((W0 b).perm y))))),
      ((MW b).vm y).trans (c5.2.1.trans (((UW b).vm y).trans (c3.2.1.trans
        (((W2 b).vm y).trans ((W0 b).vm y)))))⟩
  have RD1 : ∀ b y, ¬ Win (fB (s false).sp) 0x60 y → ¬ R398 y → ¬ InRange (alB p.st.brkStart) 8192 y →
      (M b).read8 y = (m0M s p.st.availMetaCount b).read8 y := fun b y hw h3 h => by
    have c5 := pvc (m5o b y (nL y h)); have c3 := pvc (m3out b y h)
    exact ((MW b).rd y hw).trans (c5.2.2.trans (((UW b).rd y hw).trans (c3.2.2.trans ((W2 b).rd y h3))))
  have nW60 : ∀ y, InRange (alB p.st.brkStart) 8192 y → ¬ Win (fB (s false).sp) 0x60 y :=
    fun y h w => winNR' y w h
  have PL : ∀ b y, InRange (alB p.st.brkStart) 4096 y → (M b).perm y = some Perm.protNone ∧
      (M b).vmMeta y = some VmMeta.defaultMeta ∧ (M b).read8 y = 0#8 := fun b y h => by
    have hN : InRange (alB p.st.brkStart) 8192 y := by unfold InRange at h ⊢; omega
    obtain ⟨a1, a2, a3⟩ := m5L b y h
    exact ⟨((MW b).perm y).trans a1, ((MW b).vm y).trans a2, ((MW b).rd y (nW60 y hN)).trans a3⟩
  have PH : ∀ b y, InRange (alB p.st.brkStart) 8192 y → ¬ InRange (alB p.st.brkStart) 4096 y →
      (M b).perm y = some Perm.rw ∧ (M b).vmMeta y = some VmMeta.defaultMeta ∧ (M b).read8 y = 0#8 :=
    fun b y h hl => by
      have c5 := pvc (m5o b y hl)
      have cu := Uin b y h
      exact ⟨((MW b).perm y).trans (c5.1.trans cu.1), ((MW b).vm y).trans (c5.2.1.trans cu.2.1),
        ((MW b).rd y (nW60 y h)).trans (c5.2.2.trans cu.2.2)⟩
  have rwM : ∀ b y, IsRw (s b).mem y → IsRw (M b) y := fun b y h =>
    Q772.isRw_congr_q837l (PV b y (rwNR b y h)) h
  -- 0x100bd28: add x1, x20, #0x218
  have v20 : ∀ b, mmRegsI (v0 b) (b1A p.st.brkStart) (alB p.st.brkStart) 20#5 = 0x1011000#64 := fun b => by
    simp only [mmRegsI, upd]; simp [h20 b]
  refine stR_q837l hT hlt 0xad28 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100bd2c#64
    1 (fun _ => 0x1011218#64) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT b).regs, v20 b, (hT b).pc]; rfl)
    (fun T1 hT1 => ?_)
  -- lsr x0, x24, #12
  refine stR_q837l hT1 hlt 0xad2c (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 24#5) 12 63) 0x100bd30#64
    0 (fun _ => 1#64) rfl
    (fun b => by
      rw [x_lsr12_0_q837l, (hT1 b).regs, (hT1 b).pc]
      simp only [upd, mmRegsI]; simp [h24 b])
    (fun T2 hT2 => ?_)
  clear hT hT1
  have M28' : ∀ b, Q772.RwN (M b) (mallocCtxAddr + 0x28#64) 8 := fun b i hi =>
    rwM b _ (ctx_rw_q837l (hctx b) (Or.inl (by
      rw [show mallocCtxAddr + 0x28#64 = mallocCtxAddr + BitVec.ofNat 64 0x28 from rfl]
      exact ctx_word_q837l 0x28 i (by omega))))
  have M398 : ∀ b, Q772.RwN (M b) (mallocCtxAddr + 0x398#64) 8 := fun b i hi =>
    rwM b _ (ctx_rw_q837l (hctx b) (Or.inl (by
      rw [show mallocCtxAddr + 0x398#64 = mallocCtxAddr + BitVec.ofNat 64 0x398 from rfl]
      exact ctx_word_q837l 0x398 i (by omega))))
  -- str x0, [x1, #0x28]
  refine sSt_q837l hT2 hlt 0xad30 .X64 (.gpr 0#5) (.Offset (.gpr 1#5) 0x28#64) (mallocCtxAddr + 0x28#64)
    (fun _ => 1#64) rfl (fun b => by simp [(hT2 b).regs, upd, mallocCtxAddr]) M28'
    (fun b => by simp [(hT2 b).regs, upd])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT2 b).code (M28' b))
    (fun T3 hT3 => ?_)
  clear hT2
  have M398' : ∀ b, Q772.RwN (((M b).writeSized .X64 (mallocCtxAddr + 0x28#64) 1#64))
      (mallocCtxAddr + 0x398#64) 8 := fun b => by
    simp only [Mem.writeSized]; exact Q772.rwN_write64_q837l _ _ (M398 b)
  -- str x22, [x1, #0x398]
  refine sSt_q837l hT3 hlt 0xad34 .X64 (.gpr 22#5) (.Offset (.gpr 1#5) 0x398#64) (mallocCtxAddr + 0x398#64)
    (fun _ => alB p.st.brkStart + 8192#64) rfl (fun b => by simp [(hT3 b).regs, upd, mallocCtxAddr]) M398'
    (fun b => by simp [(hT3 b).regs, upd, mmRegsI, h22 b])
    (fun b => by simp only [Mem.writeSized]; exact Q772.code_write64_q837l _ (hT3 b).code (M398' b))
    (fun T4 hT4 => ?_)
  clear hT3
  -- b 0x100bdcc
  refine stJ_q837l hT4 hlt 0xad38 (.b 0x94#64) 0x100bdcc#64 rfl
    (fun b => by rw [x_b_q837l, (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
  clear hT4
  have hT6 : ∀ b, SV (s b) (T5 b) 0x100bdcc#64 (fB (s false).sp) (mtB1 (M b) (alB p.st.brkStart))
      (upd (upd (mmRegsI (v0 b) (b1A p.st.brkStart) (alB p.st.brkStart)) 1#5 0x1011218#64) 0#5 1#64) none
      (fxOs (b1Os (s b).os (alB p.st.brkStart)) 4096) :=
    fun b => by
      have := (hT5 b).cast_q837l rfl rfl (by simp only [Mem.writeSized]; rfl) (fun _ => rfl)
      rw [hcnt b] at this; exact this
  clear hT5
  -- facts on `Mt`
  have W1 : ∀ b, Q772.Wrote (fun a => R28 a ∨ R398 a) (M b) (mtB1 (M b) (alB p.st.brkStart)) := fun b =>
    ((Q772.Wrote.w64_q837l _ r28_set_q837l (M28' b)).mono_q837l (fun a h => Or.inl h)).trans_q837l
      ((Q772.Wrote.w64_q837l _ r398_set_q837l (Q772.rwN_write64_q837l _ _ (M398 b))).mono_q837l (fun a h => Or.inr h))
  have U28 : ∀ b, U64At (mtB1 (M b) (alB p.st.brkStart)) (mallocCtxAddr + 0x28#64) 1#64 := fun b =>
    thr64_q837l (Q772.Wrote.w64_q837l (A := R398) _ r398_set_q837l (Q772.rwN_write64_q837l _ _ (M398 b)))
      (fun i hi h => by have := r398_toNat_q837l h; rw [ctxB_q837l 0x28 i (by omega)] at this; omega)
      (u64_w64_q837l (M28' b))
  have U398 : ∀ b, U64At (mtB1 (M b) (alB p.st.brkStart)) (mallocCtxAddr + 0x398#64)
      (alB p.st.brkStart + 8192#64) := fun b => u64_w64_q837l (Q772.rwN_write64_q837l _ _ (M398 b))
  have PMo : ∀ b y, ¬ InRange (alB p.st.brkStart) 8192 y →
      (mtB1 (M b) (alB p.st.brkStart)).perm y = (s b).mem.perm y := fun b y h => by
    rw [(W1 b).perm]; exact (PV b y h).1
  have VMo : ∀ b y, ¬ InRange (alB p.st.brkStart) 8192 y →
      (mtB1 (M b) (alB p.st.brkStart)).vmMeta y = (s b).mem.vmMeta y := fun b y h => by
    rw [(W1 b).vm]; exact (PV b y h).2
  have RD : ∀ b y, ¬ Win (s false).sp 336 y → ¬ R28 y → ¬ R398 y → ¬ InRange (alB p.st.brkStart) 8192 y →
      (mtB1 (M b) (alB p.st.brkStart)).read8 y = (s b).mem.read8 y := fun b y h1 h2 h3 h4 => by
    rw [(W1 b).rd y (fun h => h.elim h2 h3), RD1 b y (fun w => h1 (w60 y w)) h3 h4, (W0 b).rd y h1]
  have nrC : ∀ y, InRange (alB p.st.brkStart) 8192 y → ¬ (R28 y ∨ R398 y) := fun y h h' =>
    h'.elim (fun h'' => nrNI y h (r28_img_q837l h'')) (fun h'' => nrNI y h (r398_img_q837l h''))
  have PMi : ∀ b y, InRange (alB p.st.brkStart) 8192 y → ¬ InRange (alB p.st.brkStart) 4096 y →
      (mtB1 (M b) (alB p.st.brkStart)).perm y = some Perm.rw := fun b y h hl => by
    rw [(W1 b).perm]; exact (PH b y h hl).1
  have PMg : ∀ b y, InRange (alB p.st.brkStart) 4096 y →
      (mtB1 (M b) (alB p.st.brkStart)).perm y = some Perm.protNone := fun b y h => by
    rw [(W1 b).perm]; exact (PL b y h).1
  have VMi : ∀ b y, InRange (alB p.st.brkStart) 8192 y →
      (mtB1 (M b) (alB p.st.brkStart)).vmMeta y = some VmMeta.defaultMeta := fun b y h => by
    rw [(W1 b).vm]
    by_cases hl : InRange (alB p.st.brkStart) 4096 y
    · exact (PL b y hl).2.1
    · exact (PH b y h hl).2.1
  have RDn : ∀ b y, InRange (alB p.st.brkStart) 8192 y → (mtB1 (M b) (alB p.st.brkStart)).read8 y = 0#8 :=
    fun b y h => by
      rw [(W1 b).rd y (nrC y h)]
      by_cases hl : InRange (alB p.st.brkStart) 4096 y
      · exact (PL b y hl).2.2
      · exact (PH b y h hl).2.2
  have PMs : ∀ b y, InRange (alB p.st.brkStart) 8192 y →
      (mtB1 (M b) (alB p.st.brkStart)).perm y = (mtB1 (M (!b)) (alB p.st.brkStart)).perm y :=
    fun b y h => by
      by_cases hl : InRange (alB p.st.brkStart) 4096 y
      · rw [PMg b y hl, PMg _ y hl]
      · rw [PMi b y h hl, PMi _ y h hl]
  have rwT : ∀ b y, IsRw (s b).mem y → IsRw (mtB1 (M b) (alB p.st.brkStart)) y := fun b y h =>
    Q772.isRw_congr_q837l ⟨PMo b y (rwNR b y h), VMo b y (rwNR b y h)⟩ h
  -- the frame
  have hin : ∀ o, o + 8 ≤ 0x50 → ∀ i, i < 8 → InRange (fB (s false).sp) 0x50
      (fB (s false).sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi => by
    unfold InRange; rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have rdR : ∀ b y, InRange (fB (s false).sp) 0x50 y →
      (mtB1 (M b) (alB p.st.brkStart)).read8 y = (m0M s p.st.availMetaCount b).read8 y :=
    fun b y hy => by
      have hw : ¬ Win (fB (s false).sp) 0x60 y := fun w => by unfold Win at w; unfold InRange at hy; omega
      rw [(W1 b).rd y (fun h => h.elim (fun h' => hfi y hy (r28_img_q837l h')) (fun h' => hfi y hy (r398_img_q837l h'))),
        RD1 b y hw (fun h' => hfi y hy (r398_img_q837l h')) (winNR y (w50 y hy))]
  have r64 : ∀ b o, o + 8 ≤ 0x50 →
      (mtB1 (M b) (alB p.st.brkStart)).read64 (fB (s false).sp + BitVec.ofNat 64 o) =
        (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).read64
          (fB (s false).sp + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr_q837l (P := fun y => InRange (fB (s false).sp) 0x50 y) (rdR b) _ (fun i hi => hin o ho i hi)
  have r640 : ∀ b, (mtB1 (M b) (alB p.st.brkStart)).read64 (fB (s false).sp) =
      (rM1 (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)).read64
        (fB (s false).sp) := fun b => by
    have := r64 b 0 (by omega)
    rwa [show fB (s false).sp + BitVec.ofNat 64 0 = fB (s false).sp by simp] at this
  have e18 : fB (s false).sp + 0x10#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : fB (s false).sp + 0x20#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e38 : fB (s false).sp + 0x30#64 + 8#64 = fB (s false).sp + BitVec.ofNat 64 0x38 := by
    rw [BitVec.add_assoc]; rfl
  have RR := fun b => rM1_rd_q837l (fM (s b) (fB (s false).sp)) (VV0 s p.st.availMetaCount b) (fB (s false).sp)
  have FR := fun b => fM_rd_q837l (s b) (fB (s false).sp)
  have vv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      VV0 s p.st.availMetaCount b j = (s b).regs.read j := fun b j h1 h2 h3 => by
    show upd (upd (upd (fR (s b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5 _ j = _
    rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
    exact fR_hi_q837l _ _ _ j h1 h2 h3
  -- context words
  have ctxImg : ∀ j, j < 0x3a0 → InImage (mallocCtxAddr + BitVec.ofNat 64 j) := fun j hj => by
    unfold InImage InRange mallocCtxAddr
    rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]; simp; omega
  have ctxRD : ∀ b (c0 i : Nat), c0 + i < 0x398 → (c0 + i < 0x28 ∨ 0x30 ≤ c0 + i) →
      (mtB1 (M b) (alB p.st.brkStart)).read8 (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) =
        (s b).mem.read8 (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := fun b c0 i hc hd => by
    have hI : InImage (mallocCtxAddr + BitVec.ofNat 64 c0 + BitVec.ofNat 64 i) := by
      rw [add_ofNat_add_q837l]; exact ctxImg _ (by omega)
    refine RD b _ (fun hw => winNI _ hw hI) (fun hr => ?_) (fun hr => ?_) (fun hn => nrNI _ hn hI)
    · have := r28_toNat_q837l hr; rw [ctxB_q837l c0 i (by omega)] at this; omega
    · have := r398_toNat_q837l hr; rw [ctxB_q837l c0 i (by omega)] at this; omega
  have ctxT : ∀ b (c0 : Nat), c0 + 8 ≤ 0x398 → (c0 + 8 ≤ 0x28 ∨ 0x30 ≤ c0) → ∀ {w : BitVec 64},
      U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U64At (mtB1 (M b) (alB p.st.brkStart)) (mallocCtxAddr + BitVec.ofNat 64 c0) w :=
    fun b c0 hc hd w h =>
      bytes_tr' (fun y hy => PMo b y (rwNR b y hy)) (fun y hy => VMo b y (rwNR b y hy))
        (fun i hi => by rw [len_leBytes64_q837l] at hi; exact ctxRD b c0 i (by omega) (by omega)) h
  have ctxT32 : ∀ b (c0 : Nat), c0 + 4 ≤ 0x28 → ∀ {w : BitVec 32},
      U32At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) w →
      U32At (mtB1 (M b) (alB p.st.brkStart)) (mallocCtxAddr + BitVec.ofNat 64 c0) w :=
    fun b c0 hc w h =>
      bytes_tr' (fun y hy => PMo b y (rwNR b y hy)) (fun y hy => VMo b y (rwNR b y hy))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact ctxRD b c0 i (by omega) (by omega)) h
  have ctx0T : ∀ b {w : BitVec 64}, U64At (s b).mem mallocCtxAddr w →
      U64At (mtB1 (M b) (alB p.st.brkStart)) mallocCtxAddr w := fun b w h => by
    have := ctxT b 0 (by omega) (Or.inl (by omega)) (w := w)
      (by rwa [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr by simp])
    rwa [show mallocCtxAddr + BitVec.ofNat 64 0 = mallocCtxAddr by simp] at this
  -- regions
  have brkOld : ∀ y, ¬ InBrkArea p.st y := fun y h => by
    have h1 := h.1; have h2 := h.2; rw [hbc, hP0] at *; omega
  have brkNR : ∀ y, InBrkArea (npSt p.st (b1Args p.st (alB p.st.brkStart))) y →
      InRange (alB p.st.brkStart) 8192 y := fun y h => by
    have h1 : Arm64.pageAlignUp p.st.brkStart.toNat ≤ y.toNat := h.1
    have h2 : y.toNat < (alB p.st.brkStart + 8192#64).toNat := h.2
    rw [hP0] at h1; rw [eB8] at h2
    unfold InRange; omega
  have brkNew : ∀ y, InRange (alB p.st.brkStart) 8192 y →
      InBrkArea (npSt p.st (b1Args p.st (alB p.st.brkStart))) y := fun y h => by
    unfold InRange at h
    refine ⟨by show Arm64.pageAlignUp p.st.brkStart.toNat ≤ y.toNat; rw [hP0]; omega, ?_⟩
    show y.toNat < (alB p.st.brkStart + 8192#64).toNat
    rw [eB8]; omega
  have pNR : ∀ y, InRange (alB p.st.brkStart + 4096#64) 4096 y → InRange (alB p.st.brkStart) 8192 y :=
    fun y h => by unfold InRange at h ⊢; rw [eB4] at h; omega
  have newR : ∀ y, InMRegion (npSt p.st (b1Args p.st (alB p.st.brkStart))) p.rs y →
      InMRegion p.st p.rs y ∨ InRange (alB p.st.brkStart) 8192 y := by
    intro y hy
    rcases hy with h | h | h | h
    · exact Or.inl (Or.inl h)
    · rcases np_inMetaArea_q837l.mp h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (pNR y h')
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (brkNR y h)
  have hne : ∀ (j : BitVec 5), 25 ≤ j.toNat → ∀ d : BitVec 5, d.toNat < 25 → j ≠ d :=
    fun j hj d hd e => by subst e; omega
  refine slowTail_q837l c hring hc0 hinit (a := b1Args p.st (alB p.st.brkStart)) (rs' := p.rs)
    (NR := InRange (alB p.st.brkStart) 8192) (Mt := fun b => mtB1 (M b) (alB p.st.brkStart))
    (O := fun b => fxOs (b1Os (s b).os (alB p.st.brkStart)) 4096)
    { fr29 := fun b => by rw [r640, (RR b).2.2.2.2.1, (FR b).1]
      fr30 := fun b => by rw [r64 b 8 (by omega), (RR b).2.2.2.2.2.1, (FR b).2.1]
      fr19 := fun b => by rw [r64 b 0x10 (by omega), (RR b).2.2.2.2.2.2.1, (FR b).2.2.1]
      fr20 := fun b => by
        rw [e18, r64 b 0x18 (by omega), ← e18, (RR b).2.2.2.2.2.2.2, (FR b).2.2.2]
      fr21 := fun b => by
        rw [r64 b 0x20 (by omega), (RR b).1]
        exact vv b 21#5 (by decide) (by decide) (by decide)
      fr22 := fun b => by
        rw [e28, r64 b 0x28 (by omega), ← e28, (RR b).2.1]
        exact vv b 22#5 (by decide) (by decide) (by decide)
      fr23 := fun b => by
        rw [r64 b 0x30 (by omega), (RR b).2.2.1]
        exact vv b 23#5 (by decide) (by decide) (by decide)
      fr24 := fun b => by
        rw [e38, r64 b 0x38 (by omega), ← e38, (RR b).2.2.2.1]
        exact vv b 24#5 (by decide) (by decide) (by decide)
      fw := fun b o ho i hi => rwT b _ (winRw b _ (w50' _ (win50_set_q837l h80 o ho i hi)))
      u0 := fun b => ctx0T b (hctx b).1
      u8 := fun b => ctxT32 b 0x08 (by omega) (hctx b).2.1
      uc := fun b => ctxT32 b 0x0c (by omega) (hctx b).2.2.1
      u10 := fun b => by
        have := ctxT b 0x10 (by omega) (Or.inl (by omega)) (hctx b).2.2.2.1
        rw [hring] at this; exact this
      u28 := fun b => U28 b
      u30 := fun b => ctxT b 0x30 (by omega) (Or.inr (by omega)) (hctx b).2.2.2.2.2.2.2.1
      u38 := fun b => ctxT b 0x38 (by omega) (Or.inr (by omega)) (hctx b).2.2.2.2.2.2.2.2.1
      u40 := fun b => ctxT b 0x40 (by omega) (Or.inr (by omega)) (hctx b).2.2.2.2.2.2.2.2.2.1
      u398 := fun b => U398 b
      avb := by show alB p.st.brkStart + 8192#64 = alB p.st.brkStart + 4096#64 + 4096#64; bv_omega
      cnt := by show 0 + 1 < 2 ^ 64; omega
      prw := fun b i hi => by
        have hr : InRange (alB p.st.brkStart + 4096#64) 4096 (alB p.st.brkStart + 4096#64 + BitVec.ofNat 64 i) :=
          inRange_add_q837l (by omega) hi
        have hl : ¬ InRange (alB p.st.brkStart) 4096 (alB p.st.brkStart + 4096#64 + BitVec.ofNat 64 i) := by
          unfold InRange at hr ⊢; rw [eB4] at hr; omega
        exact isRw_of_lazy_q837l (PMi b _ (pNR _ hr) hl) (lazy_dflt_q837l (VMi b _ (pNR _ hr)))
      pnr := fun i hi => pNR _ (inRange_add_q837l (by omega) hi)
      pv := fun b y hy => ⟨PMo b y hy, VMo b y hy⟩
      rd := fun b y hy => RD b y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr (Or.inl (r28_mut_q837l h))))
        (fun h => hy (Or.inr (Or.inl (Or.inr h)))) (fun h => hy (Or.inr (Or.inr h)))
      nreg := fun y hy => Or.inr (Or.inr (Or.inr (brkNew y hy)))
      nfp := fun b y hy => Or.inl ⟨hv0 b y hy, nrNI y hy⟩
      nfz := fun b y hy => Or.inl (hv0 b y hy)
      pAl := by show (alB p.st.brkStart + 4096#64).toNat % 4096 = 0; rw [eB4]; omega
      pLo := by show 65536 ≤ (alB p.st.brkStart + 4096#64).toNat; rw [eB4]; omega
      pHi := by show (alB p.st.brkStart + 4096#64).toNat + 4096 ≤ 2 ^ 48; rw [eB4]; omega
      pe := fun y => by
        by_cases h : InRange (alB p.st.brkStart) 8192 y
        · exact PMs false y h
        · rw [PMo false y h, PMo true y h]; exact c.low.2.2.2.2.1 y
      ve := fun y => by
        by_cases h : InRange (alB p.st.brkStart) 8192 y
        · rw [VMi false y h, VMi true y h]
        · rw [VMo false y h, VMo true y h]; exact c.low.2.2.2.2.2.1 y
      ml := fun a ha => by
        by_cases hw : Win (s false).sp 336 a
        · exact absurd (Or.inr (c.win336_q837l false hw)) ha
        by_cases h28 : R28 a
        · obtain ⟨i, hi, e⟩ := inR_cases_q837l h28 (by decide)
          subst e; exact u64_same_q837l (U28 false) (U28 true) hi
        by_cases hr : R398 a
        · obtain ⟨i, hi, e⟩ := inR_cases_q837l hr (by decide)
          subst e; exact u64_same_q837l (U398 false) (U398 true) hi
        by_cases hn : InRange (alB p.st.brkStart) 8192 a
        · rw [RDn false a hn, RDn true a hn]
        · rw [RD false a hw h28 hr hn, RD true a hw h28 hr hn]
          exact c.low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      os := by
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := c.os_q837l
        exact ⟨o1, rfl, o3, o4, o5, o6, o7, o8, o9, o10, by simp only [fxOs, b1Os]; rw [o11]⟩
      osf := fun b => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ph := fun b => by
        have := hph b
        show (s b).os.physMemAvail - 8192 + 4096 + 4096 = _; omega
      brk := fun b => rfl
      gr := fun y hy => by
        rcases hy with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (np_inMetaArea_q837l.mpr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact absurd h (brkOld y)
      new := fun b y hy => (newR y hy).elim Or.inl (fun h => Or.inr (hv0 b y h))
      mg := fun b => ⟨[(alB p.st.brkStart, 8192)], by simp, by simpa using hnB, fun y hy => by
        by_cases h : InRange (alB p.st.brkStart) 8192 y
        · exact Or.inr ⟨_, List.mem_singleton_self _, h⟩
        · rw [PMo b y h] at hy; exact Or.inl hy⟩
      lz := fun b i hi => absurd hi (by show ¬ i < 4096 * 0; omega)
      sep := by
        refine ⟨fun y hy => ?_, hsep.2.1, fun y ht => ?_, hsep.2.2.2.1,
          fun y hy hb => ?_, fun y h => ?_, hsep.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2⟩
        · rcases newR y hy with h | h
          · exact hsep.1 y h
          · refine ⟨by unfold InRange at h; omega, by unfold InRange at h; omega, fun ho => ?_,
              nrNI y h⟩
            have := (hmb false).2.2.2.2.2.2.1 y ho
            rw [hv0 false y h] at this; cases this
        · obtain ⟨h1, h2⟩ := hsep.2.2.1 y ht
          refine ⟨h1, fun hb => ?_⟩
          have := (top_rw_q837l (hmb false).1.2.2.2.1 ht).1
          rw [hv0 false y (brkNR y hb)] at this; cases this
        · have := (hmb false).2.2.2.2.2.2.2.2.1 y (Or.inl hy)
          rw [hv0 false y (brkNR y hb)] at this; cases this
        · rcases np_inMetaArea_q837l.mp h with h | h
          · rcases hsep.2.2.2.2.2.1 y h with h' | h'
            · exact Or.inl h'
            · exact absurd h' (brkOld y)
          · exact Or.inr (brkNew y (pNR y h))
      air := fun h => absurd h (Nat.lt_irrefl 0)
      rmap := fun b y hy => by
        by_cases h : InRange (alB p.st.brkStart) 8192 y
        · by_cases hl : InRange (alB p.st.brkStart) 4096 y
          · rw [PMg b y hl]; rfl
          · rw [PMi b y h hl]; rfl
        · rw [PMo b y h]
          refine (hmb b).2.2.2.2.2.2.2.2.1 y ?_
          rcases hy with h' | h'
          · exact Or.inl h'
          · exact absurd (brkNR y h') h
      pnone := fun b i hi => absurd hi (by show ¬ i < 4096 * 0; omega)
      si1 := fun h => absurd h (Nat.lt_irrefl 0)
      si2 := by show p.st.brkStart.toNat ≤ (alB p.st.brkStart + 8192#64).toNat; rw [eB8]; omega
      si3 := by
        show (alB p.st.brkStart + 8192#64).toNat ≤ p.st.brkStart.toNat + 8192 + 4096 * (p.st.metaAreas.length + 1)
        rw [eB8, hma]; simp; omega
      si4 := by
        show alB p.st.brkStart + 8192#64 ≠ 0#64
        intro h; have h' := congrArg BitVec.toNat h; rw [eB8] at h'; simp at h'
      si5 := fun _ => ⟨rfl, by show (alB p.st.brkStart + 8192#64).toNat % 4096 = 0; rw [eB8]; omega⟩
      si6 := fun h => by
        have := i28.1 h; rw [hav] at this
        show 2 ^ (p.st.metaAllocShift + 1) - 2 - 2 * p.st.metaAllocShift ≤
          (p.st.metaAreas.filter MetaAreaDesc.fromMmap).length + (if false = true then 1 else 0) + 0
        simp only [Bool.false_eq_true, if_false]; omega }
    hT6 (fun b => by rw [upd, if_neg (by decide), upd, if_neg (by decide)]; exact v20 b)
    (fun b => by
      rw [upd, if_neg (by decide), upd, if_neg (by decide)]; simp only [mmRegsI, upd]; simp [h21 b]; rfl)
    (fun b j h25 h29 h30 => ?_)
  have e1' : upd (upd (mmRegsI (v0 b) (b1A p.st.brkStart) (alB p.st.brkStart)) 1#5 0x1011218#64) 0#5 1#64 j
      = v0 b j := by
    simp [mmRegsI, upd, hne j h25 0#5 (by decide), hne j h25 1#5 (by decide),
      hne j h25 2#5 (by decide), hne j h25 3#5 (by decide), hne j h25 4#5 (by decide),
      hne j h25 8#5 (by decide)]
  rw [e1']
  exact hhi b j h25 h29 h30

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.b1Ok_q837l_oai := @Q812AM3.b1Ok_q837l_oai
