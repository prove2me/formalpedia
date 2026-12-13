-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:33.159067+00:00
-- url     : https://prove2.me/submissions/798fe7c8-c4fb-4047-bc1c-5e1ba96ab099

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B2b_sub_44_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11919485 11919485) (.lf 12260450 14196899)) (.spT (.lf 11897987 11897987) (.lf 12242499 14172965))) (.lf 14797846 17138924)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11876598 11876598) (.lf 12224650 14154883)) (.spT (.lf 11855317 11855317) (.lf 12212712 14131007))) (.lf 14761842 17095719)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24993030 28936876) (.lf 24993030 28936876)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11834143 11834143) (.lf 12188882 14107651)) (.spT (.lf 11813075 11813075) (.lf 12176967 14083821))) (.lf 14733038 17054663)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11792113 11792113) (.lf 12149147 14061717)) (.spT (.lf 11771256 11771256) (.lf 12137317 14043972))) (.lf 14697139 17011584)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24919951 28832477) (.lf 24919951 28832477)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11750503 11750503) (.lf 12119474 14016838)) (.spT (.lf 11729854 11729854) (.lf 12101773 13999136))) (.lf 14661243 16971301)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11709307 11709307) (.lf 12084014 13973960)) (.spT (.lf 11688862 11688862) (.lf 12066356 13950416))) (.lf 14625466 16921214)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24834822 28744658) (.lf 24834822 28744658)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11668517 11668517) (.lf 12046765 13927739)) (.spT (.lf 11648273 11648273) (.lf 12029058 13910032))) (.lf 14596929 16898643)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11628129 11628129) (.lf 12008963 13882313)) (.spT (.lf 11608083 11608083) (.lf 11997293 13870643))) (.lf 14568363 16841512)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_44_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24786364 28810122) (.spT (.lf 24127659 24127659) (.lf 24810569 28737506))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_44 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11919485 11919485) (.lf 12260450 14196899)) (.spT (.lf 11897987 11897987) (.lf 12242499 14172965))) (.lf 14797846 17138924)) (.spT (.spC (.spT (.lf 11876598 11876598) (.lf 12224650 14154883)) (.spT (.lf 11855317 11855317) (.lf 12212712 14131007))) (.lf 14761842 17095719))) (.spC (.lf 24993030 28936876) (.lf 24993030 28936876))) (.spT (.spC (.spT (.spC (.spT (.lf 11834143 11834143) (.lf 12188882 14107651)) (.spT (.lf 11813075 11813075) (.lf 12176967 14083821))) (.lf 14733038 17054663)) (.spT (.spC (.spT (.lf 11792113 11792113) (.lf 12149147 14061717)) (.spT (.lf 11771256 11771256) (.lf 12137317 14043972))) (.lf 14697139 17011584))) (.spC (.lf 24919951 28832477) (.lf 24919951 28832477)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11750503 11750503) (.lf 12119474 14016838)) (.spT (.lf 11729854 11729854) (.lf 12101773 13999136))) (.lf 14661243 16971301)) (.spT (.spC (.spT (.lf 11709307 11709307) (.lf 12084014 13973960)) (.spT (.lf 11688862 11688862) (.lf 12066356 13950416))) (.lf 14625466 16921214))) (.spC (.lf 24834822 28744658) (.lf 24834822 28744658))) (.spT (.spC (.spT (.spC (.spT (.lf 11668517 11668517) (.lf 12046765 13927739)) (.spT (.lf 11648273 11648273) (.lf 12029058 13910032))) (.lf 14596929 16898643)) (.spT (.spC (.spT (.lf 11628129 11628129) (.lf 12008963 13882313)) (.spT (.lf 11608083 11608083) (.lf 11997293 13870643))) (.lf 14568363 16841512))) (.spC (.lf 24786364 28810122) (.spT (.lf 24127659 24127659) (.lf 24810569 28737506)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B2b_sub_44_p0 c4_B2b_sub_44_p1) c4_B2b_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B2b_sub_44_p3 c4_B2b_sub_44_p4) c4_B2b_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B2b_sub_44_p6 c4_B2b_sub_44_p7) c4_B2b_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B2b_sub_44_p9 c4_B2b_sub_44_p10) c4_B2b_sub_44_p11)))

private theorem c4_B2b_sub_45_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11588136 11588136) (.lf 11973934 13843898)) (.spT (.lf 11568286 11568286) (.lf 11962286 13820602))) (.lf 14539998 16808983)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11548532 11548532) (.lf 11938751 13798274)) (.spT (.lf 11528875 11528875) (.lf 11915523 13775047))) (.lf 18502016 18502016)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24099985 24099985) (.lf 24786279 28701066)) (.spT (.lf 24072675 24072675) (.lf 24762144 28676931))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11509313 11509313) (.lf 11911594 13763549)) (.spT (.lf 11489845 11489845) (.lf 11899995 13740352))) (.lf 18469653 18469653)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11470471 11470471) (.lf 11876900 13718448)) (.spT (.lf 11451191 11451191) (.lf 11865335 13695319))) (.lf 18437655 18437655)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24045722 24045722) (.lf 24742266 28655623)) (.spT (.lf 24019123 24019123) (.lf 24718115 28619397))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11432003 11432003) (.lf 11847932 13678799)) (.spT (.lf 11412907 11412907) (.lf 11824836 13655703))) (.lf 18406014 18406014)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11393903 11393903) (.lf 11807613 13632455)) (.spT (.lf 11374988 11374988) (.lf 11796094 13615176))) (.lf 18374727 18374727)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23992870 23992870) (.lf 24710089 28595497)) (.spT (.lf 23966961 23966961) (.lf 24685935 28571342))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11356164 11356164) (.lf 11778825 13595254)) (.spT (.lf 11337429 11337429) (.lf 11761580 13572259))) (.lf 18343787 18343787)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11318783 11318783) (.lf 11750127 13559101)) (.spT (.lf 11300225 11300225) (.lf 11732915 13536151))) (.lf 18313191 18313191)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_45_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23941388 23941388) (.lf 24661874 28538662)) (.spT (.lf 23916148 23916148) (.lf 24649821 28514555))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_45 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11588136 11588136) (.lf 11973934 13843898)) (.spT (.lf 11568286 11568286) (.lf 11962286 13820602))) (.lf 14539998 16808983)) (.spT (.spC (.spT (.lf 11548532 11548532) (.lf 11938751 13798274)) (.spT (.lf 11528875 11528875) (.lf 11915523 13775047))) (.lf 18502016 18502016))) (.spC (.spT (.lf 24099985 24099985) (.lf 24786279 28701066)) (.spT (.lf 24072675 24072675) (.lf 24762144 28676931)))) (.spT (.spC (.spT (.spC (.spT (.lf 11509313 11509313) (.lf 11911594 13763549)) (.spT (.lf 11489845 11489845) (.lf 11899995 13740352))) (.lf 18469653 18469653)) (.spT (.spC (.spT (.lf 11470471 11470471) (.lf 11876900 13718448)) (.spT (.lf 11451191 11451191) (.lf 11865335 13695319))) (.lf 18437655 18437655))) (.spC (.spT (.lf 24045722 24045722) (.lf 24742266 28655623)) (.spT (.lf 24019123 24019123) (.lf 24718115 28619397))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11432003 11432003) (.lf 11847932 13678799)) (.spT (.lf 11412907 11412907) (.lf 11824836 13655703))) (.lf 18406014 18406014)) (.spT (.spC (.spT (.lf 11393903 11393903) (.lf 11807613 13632455)) (.spT (.lf 11374988 11374988) (.lf 11796094 13615176))) (.lf 18374727 18374727))) (.spC (.spT (.lf 23992870 23992870) (.lf 24710089 28595497)) (.spT (.lf 23966961 23966961) (.lf 24685935 28571342)))) (.spT (.spC (.spT (.spC (.spT (.lf 11356164 11356164) (.lf 11778825 13595254)) (.spT (.lf 11337429 11337429) (.lf 11761580 13572259))) (.lf 18343787 18343787)) (.spT (.spC (.spT (.lf 11318783 11318783) (.lf 11750127 13559101)) (.spT (.lf 11300225 11300225) (.lf 11732915 13536151))) (.lf 18313191 18313191))) (.spC (.spT (.lf 23941388 23941388) (.lf 24661874 28538662)) (.spT (.lf 23916148 23916148) (.lf 24649821 28514555)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B2b_sub_45_p0 c4_B2b_sub_45_p1) c4_B2b_sub_45_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B2b_sub_45_p3 c4_B2b_sub_45_p4) c4_B2b_sub_45_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B2b_sub_45_p6 c4_B2b_sub_45_p7) c4_B2b_sub_45_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B2b_sub_45_p9 c4_B2b_sub_45_p10) c4_B2b_sub_45_p11)))

private theorem c4_B2b_sub_46_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11281755 11281755) (.lf 11715820 13518467)) (.spT (.lf 11263371 11263371) (.lf 11704368 13495562))) (.lf 18282932 18282932)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11245073 11245073) (.lf 11681530 13473529)) (.spT (.lf 11226862 11226862) (.lf 11670100 13462099))) (.lf 18253007 18253007)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23891236 23891236) (.lf 24625947 28478746)) (.spT (.lf 23866647 23866647) (.lf 24613929 28454709))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11208735 11208735) (.lf 11653038 13440277)) (.spT (.lf 11190692 11190692) (.lf 11635943 13423182))) (.lf 18223411 18223411)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11172734 11172734) (.lf 11625859 13401420)) (.spT (.lf 11154859 11154859) (.lf 11608862 13384423))) (.lf 18194138 18194138)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23842377 23842377) (.lf 24589891 28418989)) (.spT (.lf 23818420 23818420) (.lf 24577896 28406994))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11137066 11137066) (.lf 11592324 13366271)) (.spT (.lf 11119356 11119356) (.lf 11575359 13343652))) (.lf 18165185 18165185)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11101727 11101727) (.lf 11564105 13327531)) (.spT (.lf 11084179 11084179) (.lf 11547173 13304956))) (.lf 18136547 18136547)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23794773 23794773) (.lf 24557673 28375334)) (.spT (.lf 23771431 23771431) (.lf 24545670 28351329))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11066712 11066712) (.lf 11535823 13288586)) (.spT (.lf 11049324 11049324) (.lf 11513314 13271704))) (.lf 18108220 18108220)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11032016 11032016) (.lf 11502136 13248348)) (.spT (.lf 11014787 11014787) (.lf 11490893 13237104))) (.lf 18080199 18080199)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_46_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23748390 23748390) (.lf 24525142 28327945)) (.spT (.lf 23725646 23725646) (.lf 24501121 28303924))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_46 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11281755 11281755) (.lf 11715820 13518467)) (.spT (.lf 11263371 11263371) (.lf 11704368 13495562))) (.lf 18282932 18282932)) (.spT (.spC (.spT (.lf 11245073 11245073) (.lf 11681530 13473529)) (.spT (.lf 11226862 11226862) (.lf 11670100 13462099))) (.lf 18253007 18253007))) (.spC (.spT (.lf 23891236 23891236) (.lf 24625947 28478746)) (.spT (.lf 23866647 23866647) (.lf 24613929 28454709)))) (.spT (.spC (.spT (.spC (.spT (.lf 11208735 11208735) (.lf 11653038 13440277)) (.spT (.lf 11190692 11190692) (.lf 11635943 13423182))) (.lf 18223411 18223411)) (.spT (.spC (.spT (.lf 11172734 11172734) (.lf 11625859 13401420)) (.spT (.lf 11154859 11154859) (.lf 11608862 13384423))) (.lf 18194138 18194138))) (.spC (.spT (.lf 23842377 23842377) (.lf 24589891 28418989)) (.spT (.lf 23818420 23818420) (.lf 24577896 28406994))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11137066 11137066) (.lf 11592324 13366271)) (.spT (.lf 11119356 11119356) (.lf 11575359 13343652))) (.lf 18165185 18165185)) (.spT (.spC (.spT (.lf 11101727 11101727) (.lf 11564105 13327531)) (.spT (.lf 11084179 11084179) (.lf 11547173 13304956))) (.lf 18136547 18136547))) (.spC (.spT (.lf 23794773 23794773) (.lf 24557673 28375334)) (.spT (.lf 23771431 23771431) (.lf 24545670 28351329)))) (.spT (.spC (.spT (.spC (.spT (.lf 11066712 11066712) (.lf 11535823 13288586)) (.spT (.lf 11049324 11049324) (.lf 11513314 13271704))) (.lf 18108220 18108220)) (.spT (.spC (.spT (.lf 11032016 11032016) (.lf 11502136 13248348)) (.spT (.lf 11014787 11014787) (.lf 11490893 13237104))) (.lf 18080199 18080199))) (.spC (.spT (.lf 23748390 23748390) (.lf 24525142 28327945)) (.spT (.lf 23725646 23725646) (.lf 24501121 28303924)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B2b_sub_46_p0 c4_B2b_sub_46_p1) c4_B2b_sub_46_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B2b_sub_46_p3 c4_B2b_sub_46_p4) c4_B2b_sub_46_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B2b_sub_46_p6 c4_B2b_sub_46_p7) c4_B2b_sub_46_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B2b_sub_46_p9 c4_B2b_sub_46_p10) c4_B2b_sub_46_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11919485 11919485) (.lf 12260450 14196899)) (.spT (.lf 11897987 11897987) (.lf 12242499 14172965))) (.lf 14797846 17138924)) (.spT (.spC (.spT (.lf 11876598 11876598) (.lf 12224650 14154883)) (.spT (.lf 11855317 11855317) (.lf 12212712 14131007))) (.lf 14761842 17095719))) (.spC (.lf 24993030 28936876) (.lf 24993030 28936876))) (.spT (.spC (.spT (.spC (.spT (.lf 11834143 11834143) (.lf 12188882 14107651)) (.spT (.lf 11813075 11813075) (.lf 12176967 14083821))) (.lf 14733038 17054663)) (.spT (.spC (.spT (.lf 11792113 11792113) (.lf 12149147 14061717)) (.spT (.lf 11771256 11771256) (.lf 12137317 14043972))) (.lf 14697139 17011584))) (.spC (.lf 24919951 28832477) (.lf 24919951 28832477)))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11750503 11750503) (.lf 12119474 14016838)) (.spT (.lf 11729854 11729854) (.lf 12101773 13999136))) (.lf 14661243 16971301)) (.spT (.spC (.spT (.lf 11709307 11709307) (.lf 12084014 13973960)) (.spT (.lf 11688862 11688862) (.lf 12066356 13950416))) (.lf 14625466 16921214))) (.spC (.lf 24834822 28744658) (.lf 24834822 28744658))) (.spT (.spC (.spT (.spC (.spT (.lf 11668517 11668517) (.lf 12046765 13927739)) (.spT (.lf 11648273 11648273) (.lf 12029058 13910032))) (.lf 14596929 16898643)) (.spT (.spC (.spT (.lf 11628129 11628129) (.lf 12008963 13882313)) (.spT (.lf 11608083 11608083) (.lf 11997293 13870643))) (.lf 14568363 16841512))) (.spC (.lf 24786364 28810122) (.spT (.lf 24127659 24127659) (.lf 24810569 28737506)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11588136 11588136) (.lf 11973934 13843898)) (.spT (.lf 11568286 11568286) (.lf 11962286 13820602))) (.lf 14539998 16808983)) (.spT (.spC (.spT (.lf 11548532 11548532) (.lf 11938751 13798274)) (.spT (.lf 11528875 11528875) (.lf 11915523 13775047))) (.lf 18502016 18502016))) (.spC (.spT (.lf 24099985 24099985) (.lf 24786279 28701066)) (.spT (.lf 24072675 24072675) (.lf 24762144 28676931)))) (.spT (.spC (.spT (.spC (.spT (.lf 11509313 11509313) (.lf 11911594 13763549)) (.spT (.lf 11489845 11489845) (.lf 11899995 13740352))) (.lf 18469653 18469653)) (.spT (.spC (.spT (.lf 11470471 11470471) (.lf 11876900 13718448)) (.spT (.lf 11451191 11451191) (.lf 11865335 13695319))) (.lf 18437655 18437655))) (.spC (.spT (.lf 24045722 24045722) (.lf 24742266 28655623)) (.spT (.lf 24019123 24019123) (.lf 24718115 28619397))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11432003 11432003) (.lf 11847932 13678799)) (.spT (.lf 11412907 11412907) (.lf 11824836 13655703))) (.lf 18406014 18406014)) (.spT (.spC (.spT (.lf 11393903 11393903) (.lf 11807613 13632455)) (.spT (.lf 11374988 11374988) (.lf 11796094 13615176))) (.lf 18374727 18374727))) (.spC (.spT (.lf 23992870 23992870) (.lf 24710089 28595497)) (.spT (.lf 23966961 23966961) (.lf 24685935 28571342)))) (.spT (.spC (.spT (.spC (.spT (.lf 11356164 11356164) (.lf 11778825 13595254)) (.spT (.lf 11337429 11337429) (.lf 11761580 13572259))) (.lf 18343787 18343787)) (.spT (.spC (.spT (.lf 11318783 11318783) (.lf 11750127 13559101)) (.spT (.lf 11300225 11300225) (.lf 11732915 13536151))) (.lf 18313191 18313191))) (.spC (.spT (.lf 23941388 23941388) (.lf 24661874 28538662)) (.spT (.lf 23916148 23916148) (.lf 24649821 28514555)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11281755 11281755) (.lf 11715820 13518467)) (.spT (.lf 11263371 11263371) (.lf 11704368 13495562))) (.lf 18282932 18282932)) (.spT (.spC (.spT (.lf 11245073 11245073) (.lf 11681530 13473529)) (.spT (.lf 11226862 11226862) (.lf 11670100 13462099))) (.lf 18253007 18253007))) (.spC (.spT (.lf 23891236 23891236) (.lf 24625947 28478746)) (.spT (.lf 23866647 23866647) (.lf 24613929 28454709)))) (.spT (.spC (.spT (.spC (.spT (.lf 11208735 11208735) (.lf 11653038 13440277)) (.spT (.lf 11190692 11190692) (.lf 11635943 13423182))) (.lf 18223411 18223411)) (.spT (.spC (.spT (.lf 11172734 11172734) (.lf 11625859 13401420)) (.spT (.lf 11154859 11154859) (.lf 11608862 13384423))) (.lf 18194138 18194138))) (.spC (.spT (.lf 23842377 23842377) (.lf 24589891 28418989)) (.spT (.lf 23818420 23818420) (.lf 24577896 28406994))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11137066 11137066) (.lf 11592324 13366271)) (.spT (.lf 11119356 11119356) (.lf 11575359 13343652))) (.lf 18165185 18165185)) (.spT (.spC (.spT (.lf 11101727 11101727) (.lf 11564105 13327531)) (.spT (.lf 11084179 11084179) (.lf 11547173 13304956))) (.lf 18136547 18136547))) (.spC (.spT (.lf 23794773 23794773) (.lf 24557673 28375334)) (.spT (.lf 23771431 23771431) (.lf 24545670 28351329)))) (.spT (.spC (.spT (.spC (.spT (.lf 11066712 11066712) (.lf 11535823 13288586)) (.spT (.lf 11049324 11049324) (.lf 11513314 13271704))) (.lf 18108220 18108220)) (.spT (.spC (.spT (.lf 11032016 11032016) (.lf 11502136 13248348)) (.spT (.lf 11014787 11014787) (.lf 11490893 13237104))) (.lf 18080199 18080199))) (.spC (.spT (.lf 23748390 23748390) (.lf 24525142 28327945)) (.spT (.lf 23725646 23725646) (.lf 24501121 28303924)))))) = true) :=
  ⟨c4_B2b_sub_44, c4_B2b_sub_45, c4_B2b_sub_46⟩
