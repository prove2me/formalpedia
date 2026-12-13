-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:41.754686+00:00
-- url     : https://prove2.me/submissions/5adb5289-edf8-4895-817b-33c1f823095b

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_39_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13825527 17383696) (.lf 16310299 20505589)) (.spT (.lf 13771731 17316513) (.lf 16246835 20426259))) (.lf 26193876 32927087)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13731384 17257538) (.lf 16199236 20358173)) (.spT (.lf 13691195 17195494) (.lf 16151824 20287055))) (.lf 26091656 32861178)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13625009 17102495) (.lf 16110865 20217682)) (.spT (.lf 13553795 17017418) (.lf 16063757 20154871))) (.lf 26031453 32713375)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13505916 16967045) (.lf 16007011 20093414)) (.spT (.lf 13473007 16904457) (.lf 15968008 20023208))) (.lf 25970930 32647801)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13433744 16847021) (.lf 15921474 19956684)) (.spT (.lf 13394406 16731953) (.lf 15874852 19894521))) (.lf 25951578 32501118)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13358254 16681339) (.lf 15832004 19835371)) (.spT (.lf 13325736 16627353) (.lf 15793465 19773708))) (.lf 25875623 32451994)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13231675 16578721) (.lf 15754925 19717397)) (.spT (.lf 13186538 16520327) (.lf 15701180 19648297))) (.lf 25774742 32315543)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13097779 16411466) (.lf 15668371 19594104)) (.spT (.lf 13059482 16359687) (.lf 15622557 19533018))) (.lf 25699377 32195939)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p8 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13025348 16307761) (.lf 15581724 19472799)) (.spT (.lf 12987299 16263904) (.lf 15536208 19419697))) (.lf 25679018 32130872)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p9 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12955610 16212362) (.lf 15498300 19360454)) (.spT (.lf 12923996 16167097) (.lf 15460481 19307507))) (.lf 25603859 32011734)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p10 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12886268 16113792) (.lf 15415348 19245035)) (.spT (.lf 12861074 16074708) (.lf 15385211 19199829))) (.lf 25544136 31927002)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p11 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12823644 16027638) (.lf 15340434 19143663)) (.spT (.lf 12798622 15973853) (.lf 15310501 19083798))) (.lf 25509230 31848417)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p12 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12650178 15815560) (.lf 15275687 19037775)) (.spT (.lf 12613153 15765378) (.lf 15230977 18978162))) (.lf 25454510 31769998)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p13 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12580306 15722939) (.lf 15191313 18927356)) (.spT (.lf 12555759 15684729) (.lf 15161672 18882894))) (.lf 25399822 31671884)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p14 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12522977 15639803) (.lf 15122085 18829618)) (.spT (.lf 12498565 15594435) (.lf 15092607 18778032))) (.lf 25365062 31593830)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_39_p15 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12468069 15549386) (.lf 15055782 18725214)) (.spT (.lf 12437644 15505700) (.lf 15019042 18673779))) (.lf 25290823 31496155)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_39 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13825527 17383696) (.lf 16310299 20505589)) (.spT (.lf 13771731 17316513) (.lf 16246835 20426259))) (.lf 26193876 32927087)) (.spT (.spC (.spT (.lf 13731384 17257538) (.lf 16199236 20358173)) (.spT (.lf 13691195 17195494) (.lf 16151824 20287055))) (.lf 26091656 32861178))) (.spC (.spT (.spC (.spT (.lf 13625009 17102495) (.lf 16110865 20217682)) (.spT (.lf 13553795 17017418) (.lf 16063757 20154871))) (.lf 26031453 32713375)) (.spT (.spC (.spT (.lf 13505916 16967045) (.lf 16007011 20093414)) (.spT (.lf 13473007 16904457) (.lf 15968008 20023208))) (.lf 25970930 32647801)))) (.spC (.spC (.spT (.spC (.spT (.lf 13433744 16847021) (.lf 15921474 19956684)) (.spT (.lf 13394406 16731953) (.lf 15874852 19894521))) (.lf 25951578 32501118)) (.spT (.spC (.spT (.lf 13358254 16681339) (.lf 15832004 19835371)) (.spT (.lf 13325736 16627353) (.lf 15793465 19773708))) (.lf 25875623 32451994))) (.spC (.spT (.spC (.spT (.lf 13231675 16578721) (.lf 15754925 19717397)) (.spT (.lf 13186538 16520327) (.lf 15701180 19648297))) (.lf 25774742 32315543)) (.spT (.spC (.spT (.lf 13097779 16411466) (.lf 15668371 19594104)) (.spT (.lf 13059482 16359687) (.lf 15622557 19533018))) (.lf 25699377 32195939))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13025348 16307761) (.lf 15581724 19472799)) (.spT (.lf 12987299 16263904) (.lf 15536208 19419697))) (.lf 25679018 32130872)) (.spT (.spC (.spT (.lf 12955610 16212362) (.lf 15498300 19360454)) (.spT (.lf 12923996 16167097) (.lf 15460481 19307507))) (.lf 25603859 32011734))) (.spC (.spT (.spC (.spT (.lf 12886268 16113792) (.lf 15415348 19245035)) (.spT (.lf 12861074 16074708) (.lf 15385211 19199829))) (.lf 25544136 31927002)) (.spT (.spC (.spT (.lf 12823644 16027638) (.lf 15340434 19143663)) (.spT (.lf 12798622 15973853) (.lf 15310501 19083798))) (.lf 25509230 31848417)))) (.spC (.spC (.spT (.spC (.spT (.lf 12650178 15815560) (.lf 15275687 19037775)) (.spT (.lf 12613153 15765378) (.lf 15230977 18978162))) (.lf 25454510 31769998)) (.spT (.spC (.spT (.lf 12580306 15722939) (.lf 15191313 18927356)) (.spT (.lf 12555759 15684729) (.lf 15161672 18882894))) (.lf 25399822 31671884))) (.spC (.spT (.spC (.spT (.lf 12522977 15639803) (.lf 15122085 18829618)) (.spT (.lf 12498565 15594435) (.lf 15092607 18778032))) (.lf 25365062 31593830)) (.spT (.spC (.spT (.lf 12468069 15549386) (.lf 15055782 18725214)) (.spT (.lf 12437644 15505700) (.lf 15019042 18673779))) (.lf 25290823 31496155)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p0 c4_B4_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p2 c4_B4_sub_39_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p4 c4_B4_sub_39_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p6 c4_B4_sub_39_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p8 c4_B4_sub_39_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p10 c4_B4_sub_39_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p12 c4_B4_sub_39_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B4_sub_39_p14 c4_B4_sub_39_p15))))

private theorem c4_B4_sub_40_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12410584 15409028) (.lf 14986365 18628755)) (.spT (.lf 12380402 15373123) (.lf 14949920 18585020))) (.lf 25259836 31470287)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12350221 15329582) (.lf 14913474 18533649)) (.spT (.lf 12326123 15292185) (.lf 14884375 18490000))) (.lf 25210549 31379223)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12244032 15195491) (.lf 14855318 18445092)) (.spT (.lf 12220117 15158316) (.lf 14826304 18401570))) (.lf 25175855 31282084)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12196308 15119059) (.lf 14797417 18355994)) (.spT (.lf 12160542 15077925) (.lf 14754022 18305368))) (.lf 25102241 31253507)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12136790 15042807) (.lf 14725205 18263946)) (.spT (.lf 12101128 14994582) (.lf 14681938 18206256))) (.lf 25106402 31146887)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12084760 14964353) (.lf 14662078 18171682)) (.spT (.lf 12003995 14877659) (.lf 14633441 18135886))) (.lf 25057414 31134223)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12035163 14840984) (.lf 14601903 18092189)) (.spT (.lf 11954752 14797468) (.lf 14573412 18042329))) (.lf 24996358 31050653)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_40_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11931437 14763702) (.lf 14544990 18002235)) (.spT (.lf 11857218 14725815) (.lf 14523673 17959602))) (.lf 25012620 30996131)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_40 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12410584 15409028) (.lf 14986365 18628755)) (.spT (.lf 12380402 15373123) (.lf 14949920 18585020))) (.lf 25259836 31470287)) (.spT (.spC (.spT (.lf 12350221 15329582) (.lf 14913474 18533649)) (.spT (.lf 12326123 15292185) (.lf 14884375 18490000))) (.lf 25210549 31379223))) (.spC (.spT (.spC (.spT (.lf 12244032 15195491) (.lf 14855318 18445092)) (.spT (.lf 12220117 15158316) (.lf 14826304 18401570))) (.lf 25175855 31282084)) (.spT (.spC (.spT (.lf 12196308 15119059) (.lf 14797417 18355994)) (.spT (.lf 12160542 15077925) (.lf 14754022 18305368))) (.lf 25102241 31253507)))) (.spC (.spC (.spT (.spC (.spT (.lf 12136790 15042807) (.lf 14725205 18263946)) (.spT (.lf 12101128 14994582) (.lf 14681938 18206256))) (.lf 25106402 31146887)) (.spT (.spC (.spT (.lf 12084760 14964353) (.lf 14662078 18171682)) (.spT (.lf 12003995 14877659) (.lf 14633441 18135886))) (.lf 25057414 31134223))) (.spC (.spT (.spC (.spT (.lf 12035163 14840984) (.lf 14601903 18092189)) (.spT (.lf 11954752 14797468) (.lf 14573412 18042329))) (.lf 24996358 31050653)) (.spT (.spC (.spT (.lf 11931437 14763702) (.lf 14544990 18002235)) (.spT (.lf 11857218 14725815) (.lf 14523673 17959602))) (.lf 25012620 30996131))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B4_sub_40_p0 c4_B4_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B4_sub_40_p2 c4_B4_sub_40_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B4_sub_40_p4 c4_B4_sub_40_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B4_sub_40_p6 c4_B4_sub_40_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13825527 17383696) (.lf 16310299 20505589)) (.spT (.lf 13771731 17316513) (.lf 16246835 20426259))) (.lf 26193876 32927087)) (.spT (.spC (.spT (.lf 13731384 17257538) (.lf 16199236 20358173)) (.spT (.lf 13691195 17195494) (.lf 16151824 20287055))) (.lf 26091656 32861178))) (.spC (.spT (.spC (.spT (.lf 13625009 17102495) (.lf 16110865 20217682)) (.spT (.lf 13553795 17017418) (.lf 16063757 20154871))) (.lf 26031453 32713375)) (.spT (.spC (.spT (.lf 13505916 16967045) (.lf 16007011 20093414)) (.spT (.lf 13473007 16904457) (.lf 15968008 20023208))) (.lf 25970930 32647801)))) (.spC (.spC (.spT (.spC (.spT (.lf 13433744 16847021) (.lf 15921474 19956684)) (.spT (.lf 13394406 16731953) (.lf 15874852 19894521))) (.lf 25951578 32501118)) (.spT (.spC (.spT (.lf 13358254 16681339) (.lf 15832004 19835371)) (.spT (.lf 13325736 16627353) (.lf 15793465 19773708))) (.lf 25875623 32451994))) (.spC (.spT (.spC (.spT (.lf 13231675 16578721) (.lf 15754925 19717397)) (.spT (.lf 13186538 16520327) (.lf 15701180 19648297))) (.lf 25774742 32315543)) (.spT (.spC (.spT (.lf 13097779 16411466) (.lf 15668371 19594104)) (.spT (.lf 13059482 16359687) (.lf 15622557 19533018))) (.lf 25699377 32195939))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13025348 16307761) (.lf 15581724 19472799)) (.spT (.lf 12987299 16263904) (.lf 15536208 19419697))) (.lf 25679018 32130872)) (.spT (.spC (.spT (.lf 12955610 16212362) (.lf 15498300 19360454)) (.spT (.lf 12923996 16167097) (.lf 15460481 19307507))) (.lf 25603859 32011734))) (.spC (.spT (.spC (.spT (.lf 12886268 16113792) (.lf 15415348 19245035)) (.spT (.lf 12861074 16074708) (.lf 15385211 19199829))) (.lf 25544136 31927002)) (.spT (.spC (.spT (.lf 12823644 16027638) (.lf 15340434 19143663)) (.spT (.lf 12798622 15973853) (.lf 15310501 19083798))) (.lf 25509230 31848417)))) (.spC (.spC (.spT (.spC (.spT (.lf 12650178 15815560) (.lf 15275687 19037775)) (.spT (.lf 12613153 15765378) (.lf 15230977 18978162))) (.lf 25454510 31769998)) (.spT (.spC (.spT (.lf 12580306 15722939) (.lf 15191313 18927356)) (.spT (.lf 12555759 15684729) (.lf 15161672 18882894))) (.lf 25399822 31671884))) (.spC (.spT (.spC (.spT (.lf 12522977 15639803) (.lf 15122085 18829618)) (.spT (.lf 12498565 15594435) (.lf 15092607 18778032))) (.lf 25365062 31593830)) (.spT (.spC (.spT (.lf 12468069 15549386) (.lf 15055782 18725214)) (.spT (.lf 12437644 15505700) (.lf 15019042 18673779))) (.lf 25290823 31496155)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12410584 15409028) (.lf 14986365 18628755)) (.spT (.lf 12380402 15373123) (.lf 14949920 18585020))) (.lf 25259836 31470287)) (.spT (.spC (.spT (.lf 12350221 15329582) (.lf 14913474 18533649)) (.spT (.lf 12326123 15292185) (.lf 14884375 18490000))) (.lf 25210549 31379223))) (.spC (.spT (.spC (.spT (.lf 12244032 15195491) (.lf 14855318 18445092)) (.spT (.lf 12220117 15158316) (.lf 14826304 18401570))) (.lf 25175855 31282084)) (.spT (.spC (.spT (.lf 12196308 15119059) (.lf 14797417 18355994)) (.spT (.lf 12160542 15077925) (.lf 14754022 18305368))) (.lf 25102241 31253507)))) (.spC (.spC (.spT (.spC (.spT (.lf 12136790 15042807) (.lf 14725205 18263946)) (.spT (.lf 12101128 14994582) (.lf 14681938 18206256))) (.lf 25106402 31146887)) (.spT (.spC (.spT (.lf 12084760 14964353) (.lf 14662078 18171682)) (.spT (.lf 12003995 14877659) (.lf 14633441 18135886))) (.lf 25057414 31134223))) (.spC (.spT (.spC (.spT (.lf 12035163 14840984) (.lf 14601903 18092189)) (.spT (.lf 11954752 14797468) (.lf 14573412 18042329))) (.lf 24996358 31050653)) (.spT (.spC (.spT (.lf 11931437 14763702) (.lf 14544990 18002235)) (.spT (.lf 11857218 14725815) (.lf 14523673 17959602))) (.lf 25012620 30996131))))) = true) :=
  ⟨c4_B4_sub_39, c4_B4_sub_40⟩
